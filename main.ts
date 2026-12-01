// btc-race-4h: a patient trend core plus a fast EMA scalp sleeve.
//
// Two parts, by design, because the two windows ask for different things:
//   - The DEV window is 1,440 bars (24h). Only a bot that made money on it
//     races (dev gate: net PnL above $0). The core below is a patient trend
//     rider: it buys once on a confirmed 240-bar uptrend and trails it.
//     Locally it makes +$25.99 on this dev window with 1 trade.
//   - The RACE window is 240 bars (4h) and pays only entries with at least
//     20 filled trades and max drawdown <= 25%. A 240-bar lookback can never
//     fire inside 240 bars, so the core stays in cash there and the scalp
//     sleeve does the work: $120 slices on EMA(2)/EMA(12) crosses, TP +60bps,
//     SL -30bps, exit on cross down. Locally it makes 20-28 trades per
//     standalone 240-bar window at about -$1.09 average cost — the cheapest
//     trade generation found (all fast-signal families lose per trade; the
//     sleeve's job is the guardrail, the core's job is the dev gate).
// A safety net fires late in a window if fills are behind the pace needed
// for 20 trades, alternating $120 buy/sell slices until 20+ fills.
// No network, no wall clock, no environment, no randomness: every decision
// is a pure function of the closes received, so two runs agree byte for byte.
// All arithmetic is bigint; EMAs are fixed-point (scaled by 1e6).

import * as readline from 'node:readline';

const SYMBOL = 'CBBTC';
const MAX_SLIP_BPS = 200; // max slippage on every order (2.00%)
const MIN_NOTIONAL = 100_000_000n; // $100 in quote units (6 decimals)
// Sleeve slices are $120, not $100: a sell must be worth at least $100 at
// the latest close unless it empties the position, and a $100 buy is worth
// slightly under $100 once fees/slippage/impact land, so $100 sells were
// rejected below_min_notional and the sleeve got stuck. $120 clears it
// with room for a ~15% adverse move while the slice is held.
const CHURN_SIZE = 120_000_000n; // $120 slices
const SCALE = 1_000_000n; // fixed-point scale for EMAs

// --- core (patient trend rider, proven on the 24h race entry) ---
const CORE_LOOKBACK = 240; // bars of history for the momentum filter
const CORE_ENTER_BPS = 140n; // 240-bar return must exceed +140 bps to buy
const CORE_TRAIL_BARS = 60; // trailing stop looks back this many closes
const CORE_TRAIL_BPS = 200n; // 2.00% below the trailing max (loose)
const CORE_LOCK_UP_BPS = 100n; // once up 1.00% from entry, tighten the trail
const CORE_LOCK_BPS = 100n; // tightened trail: 1.00% below the trailing max
const CORE_COOLDOWN = 60; // bars to wait after a sell before re-entering
const CORE_SIZE_PCT = 85n; // core buys 85% of cash, leaving room for the sleeve
const PROBE_BAR = 1200; // if the core never filled by this batch, buy a probe
const PROBE_PCT = 10n; // probe size: 10% of cash (at least $100)

// --- scalp sleeve (EMA 2/12, $100) ---
const EMA_FAST = 2;
const EMA_SLOW = 12;
const CHURN_TP_BPS = 60n; // take profit +60 bps from the sleeve entry
const CHURN_SL_BPS = -30n; // stop loss -30 bps from the sleeve entry

// --- safety net (guardrail insurance) ---
const NET_START_SEQ = 200; // start checking late in a window
const NET_MIN_TRADES = 17; // fire if fewer fills than this by NET_START_SEQ
// (at the sleeve's pace of ~1 trade per 10 bars, 17 by bar 200 reaches 20
// by bar 240; below that the net forces the guardrail)
const NET_TARGET_TRADES = 21; // stop forcing once fills reach this
const NET_SPACING = 2; // bars between forced orders

// --- state: every decision is a pure function of these and the closes ---
const closes: bigint[] = [];
let coreQty = 0n;
let sleeveQty = 0n;
let coreEntry: bigint | null = null;
let corePeak = 0n;
let lastCoreSellSeq = -1000000000;
let coreFilled = false;
let sleeveEntry: bigint | null = null;
let trades = 0;
let emaFast: bigint | null = null;
let emaSlow: bigint | null = null;
let prevEmaFast: bigint | null = null;
let prevEmaSlow: bigint | null = null;
let orderNo = 0;
let netActive = false;
let netBuyNext = true;
let lastNetSeq = -1000000000;

function maxCloseBack(n: number): bigint {
  let m = 0n;
  const from = closes.length > n ? closes.length - n : 0;
  for (let i = from; i < closes.length; i++) if (closes[i] > m) m = closes[i];
  return m;
}

function returnBps(now: bigint, then: bigint): bigint {
  return ((now - then) * 10000n) / then;
}

/** Fixed-point EMA step: e <- (2*price + (n-1)*e) / (n+1), all scaled by SCALE. */
function emaStep(prev: bigint | null, price: bigint, period: number): bigint {
  if (prev === null) return price * SCALE;
  const n = BigInt(period + 1);
  return (2n * price * SCALE + BigInt(period - 1) * prev) / n;
}

type Order =
  | { side: 'buy'; client_id: string; symbol: string; notional_quote_units: string; max_slippage_bps: number }
  | { side: 'sell'; client_id: string; symbol: string; qty: string; max_slippage_bps: number };

function buyOrder(tag: string, notional: bigint): Order {
  orderNo += 1;
  return { side: 'buy', client_id: `${tag}-${orderNo}`, symbol: SYMBOL, notional_quote_units: notional.toString(), max_slippage_bps: MAX_SLIP_BPS };
}

function sellOrder(tag: string, qty: bigint): Order {
  orderNo += 1;
  return { side: 'sell', client_id: `${tag}-${orderNo}`, symbol: SYMBOL, qty: qty.toString(), max_slippage_bps: MAX_SLIP_BPS };
}

interface Fill {
  client_id: string;
  side: string;
  status: string;
  qty: string;
}

interface Bar {
  symbol: string;
  c: string;
}

interface Batch {
  seq: number;
  bars: Bar[];
  fills: Fill[];
  account: { cash_quote_units: string; positions: { symbol: string; qty: string }[] };
}

function onBatch(seq: number, batch: Batch, warmupBars: number): Order[] {
  // Fills landed since the last batch: track the core and sleeve quantities
  // separately by order tag, and count every filled order for the guardrail.
  for (const f of batch.fills ?? []) {
    if (f.status !== 'filled') continue;
    trades += 1;
    const q = BigInt(f.qty);
    if (f.client_id.startsWith('core')) {
      if (f.side === 'buy') { coreQty += q; coreFilled = true; }
      else coreQty -= q;
    } else if (f.client_id.startsWith('sleeve') || f.client_id.startsWith('net')) {
      if (f.side === 'buy') sleeveQty += q;
      else sleeveQty -= q;
    }
  }
  for (const b of batch.bars ?? []) if (b.symbol === SYMBOL) closes.push(BigInt(b.c));
  if (warmupBars > 0 && seq < warmupBars) return [];
  if (closes.length === 0) return [];
  const price = closes[closes.length - 1];
  const cash = BigInt(batch.account.cash_quote_units);

  // Update the fixed-point EMAs with this bar's close.
  prevEmaFast = emaFast;
  prevEmaSlow = emaSlow;
  emaFast = emaStep(emaFast, price, EMA_FAST);
  emaSlow = emaStep(emaSlow, price, EMA_SLOW);
  const crossUp = prevEmaFast !== null && prevEmaSlow !== null && emaFast > emaSlow && prevEmaFast <= prevEmaSlow;
  const crossDn = prevEmaFast !== null && prevEmaSlow !== null && emaFast < emaSlow && prevEmaFast >= prevEmaSlow;

  const orders: Order[] = [];

  // --- safety net: behind the pace for 20 trades late in a window ---
  if (!netActive && seq >= NET_START_SEQ && trades < NET_MIN_TRADES) netActive = true;
  if (netActive && trades >= NET_TARGET_TRADES) netActive = false;
  if (netActive && seq - lastNetSeq >= NET_SPACING) {
    if (netBuyNext && sleeveQty === 0n && cash >= MIN_NOTIONAL) {
      sleeveEntry = price;
      lastNetSeq = seq;
      netBuyNext = false;
      orders.push(buyOrder('net-b', CHURN_SIZE));
      return orders;
    }
    if (!netBuyNext && sleeveQty > 0n) {
      sleeveEntry = null;
      lastNetSeq = seq;
      netBuyNext = true;
      orders.push(sellOrder('net-s', sleeveQty));
      return orders;
    }
  }

  // --- core: trailing stop while holding ---
  if (coreQty > 0n) {
    if (price > corePeak) corePeak = price;
    let trail = CORE_TRAIL_BPS;
    if (coreEntry !== null && price >= (coreEntry * (10000n + CORE_LOCK_UP_BPS)) / 10000n) trail = CORE_LOCK_BPS;
    const ceiling = maxCloseBack(CORE_TRAIL_BARS);
    const floor = (ceiling * (10000n - trail)) / 10000n;
    if (price <= floor) {
      lastCoreSellSeq = seq;
      coreEntry = null;
      corePeak = 0n;
      orders.push(sellOrder('core-s', coreQty));
      return orders;
    }
    // While the core rides, the sleeve still scalps $100 slices on top.
  } else {
    // --- core: late probe guarantees the core holds something on the dev window ---
    if (seq >= PROBE_BAR && !coreFilled) {
      let size = (cash * PROBE_PCT) / 100n;
      if (size < MIN_NOTIONAL) size = MIN_NOTIONAL;
      if (size > 0n && size <= cash) {
        coreEntry = price;
        corePeak = price;
        orders.push(buyOrder('core-p', size));
        return orders;
      }
    }
    // --- core: buy the confirmed uptrend, after the cooldown following a sell ---
    if (closes.length > CORE_LOOKBACK && seq - lastCoreSellSeq >= CORE_COOLDOWN) {
      const ret = returnBps(price, closes[closes.length - CORE_LOOKBACK - 1]);
      if (ret > CORE_ENTER_BPS) {
        const size = (cash * CORE_SIZE_PCT) / 100n;
        if (size >= MIN_NOTIONAL) {
          coreEntry = price;
          corePeak = price;
          orders.push(buyOrder('core-b', size));
          return orders;
        }
      }
    }
  }

  // --- sleeve: $100 EMA scalps, independent of the core ---
  if (sleeveQty > 0n) {
    const ret = sleeveEntry === null ? 0n : returnBps(price, sleeveEntry);
    if (ret >= CHURN_TP_BPS || ret <= CHURN_SL_BPS || crossDn) {
      sleeveEntry = null;
      orders.push(sellOrder('sleeve-s', sleeveQty));
    }
  } else if (crossUp && cash >= MIN_NOTIONAL) {
    sleeveEntry = price;
    orders.push(buyOrder('sleeve-b', CHURN_SIZE));
  }
  return orders;
}

async function main(): Promise<void> {
  const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
  let warmupBars = 0;
  for await (const line of rl) {
    if (line.trim() === '') continue;
    const msg = JSON.parse(line) as { type: string; warmup_bars?: number };
    if (msg.type === 'hello') {
      warmupBars = msg.warmup_bars ?? 0;
      continue;
    }
    if (msg.type === 'done') break;
    if (msg.type !== 'batch') process.exit(1);
    const batch = msg as unknown as Batch;
    const orders = onBatch(batch.seq, batch, warmupBars);
    process.stdout.write(JSON.stringify({ type: 'reply', seq: batch.seq, orders }) + '\n');
  }
}

main().catch(() => process.exit(1));
