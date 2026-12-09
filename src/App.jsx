import React, { useState, useEffect, useRef, useMemo, useCallback } from 'react';
import {
  CandlestickChart, TrendingUp, Activity, Layers, Play, Pause, SkipForward,
  Upload, RefreshCw, Eye, EyeOff, Lock, Unlock, Trash2, Plus, CheckCircle2,
  Circle, Users, Copy, Download, Share2, Sliders, Square, Minus, ArrowUpRight,
  Crosshair, Calendar, Shuffle, PanelRightClose, PanelRightOpen, ChevronUp,
  ChevronDown, ZoomIn, ZoomOut, RotateCcw, Sparkles, BookOpen, ShieldAlert
} from 'lucide-react';

// ============================================================================
// 1. REAL HISTORICAL DATA ENGINE & MT5/TRADINGVIEW CSV PARSER (NO MOCK DATA)
// ============================================================================
const BINANCE_SYMBOLS = {
  XAUUSD: 'PAXGUSDT',
  EURUSD: 'EURUSDT',
};

const TF_TO_BINANCE = {
  1: '1m', 3: '3m', 5: '5m', 15: '15m', 30: '30m',
  60: '1h', 120: '2h', 240: '4h', 360: '6h', 720: '12h',
  1440: '1d', 10080: '1w'
};

function getClosestBinanceInterval(targetMinutes) {
  const supported = [1, 3, 5, 15, 30, 60, 120, 240, 360, 720, 1440, 10080];
  let best = 15;
  for (const m of supported) {
    if (m <= targetMinutes && targetMinutes % m === 0) best = m;
  }
  return { baseMinutes: best, intervalStr: TF_TO_BINANCE[best] || '15m' };
}

function resampleCandles(baseCandles, targetMinutes) {
  if (!baseCandles || baseCandles.length === 0) return [];
  const bucketSec = targetMinutes * 60;
  const map = new Map();
  for (const c of baseCandles) {
    const bStart = Math.floor(c.timestamp / bucketSec) * bucketSec;
    if (!map.has(bStart)) {
      map.set(bStart, {
        timestamp: bStart,
        open: c.open,
        high: c.high,
        low: c.low,
        close: c.close,
        volume: c.volume || 0,
      });
    } else {
      const existing = map.get(bStart);
      if (c.high > existing.high) existing.high = c.high;
      if (c.low < existing.low) existing.low = c.low;
      existing.close = c.close;
      existing.volume += c.volume || 0;
    }
  }
  return Array.from(map.values()).sort((a, b) => a.timestamp - b.timestamp);
}

function computeHeikinAshi(candles) {
  if (!candles.length) return [];
  const ha = [];
  for (let i = 0; i < candles.length; i++) {
    const c = candles[i];
    const haClose = (c.open + c.high + c.low + c.close) / 4;
    const haOpen = i === 0 ? (c.open + c.close) / 2 : (ha[i - 1].open + ha[i - 1].close) / 2;
    const haHigh = Math.max(c.high, haOpen, haClose);
    const haLow = Math.min(c.low, haOpen, haClose);
    ha.push({ ...c, open: haOpen, high: haHigh, low: haLow, close: haClose });
  }
  return ha;
}

function parseHistoricalCSV(text) {
  const lines = text.trim().split(/\r?\n/);
  const parsed = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim();
    if (!line || line.startsWith('<DATE>') || line.toLowerCase().startsWith('date') || line.toLowerCase().startsWith('time')) continue;
    const delim = line.includes('\t') ? '\t' : line.includes(';') ? ';' : ',';
    const cols = line.split(delim).map(s => s.trim().replace(/^"|"$/g, ''));
    if (cols.length < 5) continue;

    let ts = null;
    let offset = 0;
    // MT5 format: YYYY.MM.DD \t HH:MM(:SS) \t OPEN \t HIGH \t LOW \t CLOSE
    if (/^\d{4}[.\-/]\d{2}[.\-/]\d{2}$/.test(cols[0]) && /^\d{2}:\d{2}/.test(cols[1])) {
      const dStr = cols[0].replace(/\./g, '-');
      const tStr = cols[1].length === 5 ? `${cols[1]}:00` : cols[1];
      ts = Math.floor(new Date(`${dStr}T${tStr}Z`).getTime() / 1000);
      offset = 2;
    } else {
      const rawTime = cols[0];
      if (/^\d{10}$/.test(rawTime)) ts = parseInt(rawTime, 10);
      else if (/^\d{13}$/.test(rawTime)) ts = Math.floor(parseInt(rawTime, 10) / 1000);
      else {
        const normalized = rawTime.replace(/\./g, '-').replace(' ', 'T');
        const dt = new Date(normalized.endsWith('Z') ? normalized : `${normalized}Z`);
        if (!isNaN(dt.getTime())) ts = Math.floor(dt.getTime() / 1000);
      }
      offset = 1;
    }

    const open = parseFloat(cols[offset]);
    const high = parseFloat(cols[offset + 1]);
    const low = parseFloat(cols[offset + 2]);
    const close = parseFloat(cols[offset + 3]);
    const volume = parseFloat(cols[offset + 4]) || 0;

    if (ts && !isNaN(open) && !isNaN(high) && !isNaN(low) && !isNaN(close)) {
      parsed.push({ timestamp: ts, open, high, low, close, volume });
    }
  }
  return parsed.sort((a, b) => a.timestamp - b.timestamp);
}

// ============================================================================
// 2. ICT QUANTITATIVE ENGINE (STRICT OHLC, ANTI-OVERLAP, SEQUENTIAL CHECKLIST)
// ============================================================================
function analyzeICT(candles, tfMinutes) {
  const empty = {
    swings: [], bos: [], cisd: [], fvgs: [], obs: [], liquidity: [],
    dealingRange: null, sweeps: []
  };
  if (!candles || candles.length < 20) return empty;

  const N = tfMinutes >= 60 ? 8 : 5;
  const swings = [];
  for (let i = N; i < candles.length - N; i++) {
    let isHigh = true;
    let isLow = true;
    for (let k = 1; k <= N; k++) {
      if (candles[i].high <= candles[i - k].high || candles[i].high <= candles[i + k].high) isHigh = false;
      if (candles[i].low >= candles[i - k].low || candles[i].low >= candles[i + k].low) isLow = false;
    }
    if (isHigh) swings.push({ type: 'HIGH', index: i, timestamp: candles[i].timestamp, price: candles[i].high });
    if (isLow) swings.push({ type: 'LOW', index: i, timestamp: candles[i].timestamp, price: candles[i].low });
  }

  // Liquidity Levels (EQH / EQL) & Sweeps
  const liquidity = [];
  const sweeps = [];
  const highSwings = swings.filter(s => s.type === 'HIGH');
  const lowSwings = swings.filter(s => s.type === 'LOW');

  for (let i = 1; i < highSwings.length; i++) {
    const prev = highSwings[i - 1];
    const curr = highSwings[i];
    const tol = curr.price * 0.0008;
    if (Math.abs(curr.price - prev.price) <= tol) {
      liquidity.push({ type: 'EQH', price: Math.max(prev.price, curr.price), startTs: prev.timestamp, endTs: curr.timestamp });
    }
  }
  for (let i = 1; i < lowSwings.length; i++) {
    const prev = lowSwings[i - 1];
    const curr = lowSwings[i];
    const tol = curr.price * 0.0008;
    if (Math.abs(curr.price - prev.price) <= tol) {
      liquidity.push({ type: 'EQL', price: Math.min(prev.price, curr.price), startTs: prev.timestamp, endTs: curr.timestamp });
    }
  }

  // Detect Liquidity Sweeps (wick beyond swing, close back inside)
  for (const sw of swings) {
    for (let j = sw.index + 1; j < candles.length; j++) {
      const c = candles[j];
      if (sw.type === 'HIGH') {
        if (c.high > sw.price && c.close < sw.price) {
          sweeps.push({ direction: 'BEARISH', timestamp: c.timestamp, price: c.high, sweptPrice: sw.price, index: j });
          break;
        }
        if (c.close > sw.price) break;
      } else {
        if (c.low < sw.price && c.close > sw.price) {
          sweeps.push({ direction: 'BULLISH', timestamp: c.timestamp, price: c.low, sweptPrice: sw.price, index: j });
          break;
        }
        if (c.close < sw.price) break;
      }
    }
  }

  // BOS & CISD
  const bos = [];
  const cisd = [];
  for (const sw of swings) {
    for (let j = sw.index + 1; j < candles.length; j++) {
      const c = candles[j];
      if (sw.type === 'HIGH' && c.close > sw.price) {
        bos.push({ direction: 'BULLISH', timestamp: c.timestamp, price: sw.price, startTs: sw.timestamp, index: j });
        // Find last down-close candle before swing low for CISD
        for (let m = j - 1; m >= Math.max(0, j - 12); m--) {
          if (candles[m].close < candles[m].open && c.close > candles[m].open) {
            cisd.push({ direction: 'BULLISH', timestamp: c.timestamp, price: candles[m].open, index: j });
            break;
          }
        }
        break;
      }
      if (sw.type === 'LOW' && c.close < sw.price) {
        bos.push({ direction: 'BEARISH', timestamp: c.timestamp, price: sw.price, startTs: sw.timestamp, index: j });
        for (let m = j - 1; m >= Math.max(0, j - 12); m--) {
          if (candles[m].close > candles[m].open && c.close < candles[m].open) {
            cisd.push({ direction: 'BEARISH', timestamp: c.timestamp, price: candles[m].open, index: j });
            break;
          }
        }
        break;
      }
    }
  }

  // Fair Value Gaps (FVG)
  const fvgs = [];
  for (let i = 2; i < candles.length; i++) {
    const c0 = candles[i - 2];
    const c2 = candles[i];
    if (c2.low > c0.high) {
      let mitigated = false;
      let mitigatedAt = null;
      for (let k = i + 1; k < candles.length; k++) {
        if (candles[k].low <= c2.low) {
          mitigated = true;
          mitigatedAt = candles[k].timestamp;
          break;
        }
      }
      fvgs.push({
        direction: 'BULLISH',
        top: c2.low,
        bottom: c0.high,
        timestamp: c2.timestamp,
        index: i,
        mitigated,
        mitigatedAt
      });
    } else if (c2.high < c0.low) {
      let mitigated = false;
      let mitigatedAt = null;
      for (let k = i + 1; k < candles.length; k++) {
        if (candles[k].high >= c2.high) {
          mitigated = true;
          mitigatedAt = candles[k].timestamp;
          break;
        }
      }
      fvgs.push({
        direction: 'BEARISH',
        top: c0.low,
        bottom: c2.high,
        timestamp: c2.timestamp,
        index: i,
        mitigated,
        mitigatedAt
      });
    }
  }

  // Order Blocks (OB)
  const obs = [];
  for (const b of bos.slice(-6)) {
    for (let k = b.index - 1; k >= Math.max(0, b.index - 8); k--) {
      const c = candles[k];
      if (b.direction === 'BULLISH' && c.close < c.open) {
        obs.push({ direction: 'BULLISH', top: c.high, bottom: c.low, timestamp: c.timestamp });
        break;
      }
      if (b.direction === 'BEARISH' && c.close > c.open) {
        obs.push({ direction: 'BEARISH', top: c.high, bottom: c.low, timestamp: c.timestamp });
        break;
      }
    }
  }

  // Dealing Range & OTE
  const recentHigh = highSwings.length ? highSwings[highSwings.length - 1] : null;
  const recentLow = lowSwings.length ? lowSwings[lowSwings.length - 1] : null;
  let dealingRange = null;
  if (recentHigh && recentLow) {
    const high = Math.max(recentHigh.price, recentLow.price);
    const low = Math.min(recentHigh.price, recentLow.price);
    const eq = (high + low) / 2;
    dealingRange = {
      high,
      low,
      eq,
      bullOteTop: high - (high - low) * 0.618,
      bullOteBottom: high - (high - low) * 0.786,
      bearOteBottom: low + (high - low) * 0.618,
      bearOteTop: low + (high - low) * 0.786,
      startTs: Math.min(recentHigh.timestamp, recentLow.timestamp)
    };
  }

  return {
    swings,
    bos: bos.slice(-4),
    cisd: cisd.slice(-4),
    fvgs: fvgs.slice(-8),
    obs: obs.slice(-4),
    liquidity: liquidity.slice(-4),
    dealingRange,
    sweeps: sweeps.slice(-6)
  };
}

function evaluateSequentialChecklist(steps, ict, candles) {
  if (!candles.length) return steps.map(s => ({ ...s, isChecked: false, triggeredAt: null, triggerPrice: null }));
  const dr = ict.dealingRange;
  let lastTs = 0;
  let activeDir = null;

  return steps.map((step) => {
    let matched = null;
    if (step.ruleType === 'LIQ_SWEEP') {
      const valid = ict.sweeps.filter(sw => sw.timestamp > lastTs);
      if (valid.length) {
        const pick = valid[valid.length - 1];
        matched = { timestamp: pick.timestamp, price: pick.price };
        activeDir = pick.direction;
      }
    } else if (step.ruleType === 'CISD_BOS') {
      const pool = [...ict.cisd, ...ict.bos].filter(
        x => x.timestamp > lastTs && (!activeDir || x.direction === activeDir)
      );
      if (pool.length) {
        pool.sort((a, b) => a.timestamp - b.timestamp);
        matched = { timestamp: pool[0].timestamp, price: pool[0].price };
        activeDir = pool[0].direction;
      }
    } else if (step.ruleType === 'FVG_PD') {
      const pool = ict.fvgs.filter(f => {
        if (f.timestamp < lastTs) return false;
        if (activeDir && f.direction !== activeDir) return false;
        if (!dr) return true;
        const mid = (f.top + f.bottom) / 2;
        return f.direction === 'BULLISH' ? mid <= dr.eq : mid >= dr.eq;
      });
      if (pool.length) {
        matched = { timestamp: pool[0].timestamp, price: (pool[0].top + pool[0].bottom) / 2 };
      }
    } else if (step.ruleType === 'MITIGATION') {
      const pool = ict.fvgs.filter(
        f => f.mitigated && f.mitigatedAt && f.mitigatedAt > lastTs && (!activeDir || f.direction === activeDir)
      );
      if (pool.length) {
        matched = { timestamp: pool[0].mitigatedAt, price: (pool[0].top + pool[0].bottom) / 2 };
      }
    }

    if (matched) {
      lastTs = matched.timestamp;
      return { ...step, isChecked: true, triggeredAt: matched.timestamp, triggerPrice: matched.price };
    }
    return { ...step, isChecked: false, triggeredAt: null, triggerPrice: null };
  });
}

// ============================================================================
// 3. MAIN APPLICATION COMPONENT
// ============================================================================
const DEFAULT_CHECKLIST = [
  { id: 's1', ruleType: 'LIQ_SWEEP', label: '1. Liquidity Sweep (กวาดสภาพคล่อง High/Low)' },
  { id: 's2', ruleType: 'CISD_BOS', label: '2. CISD / BOS (เปลี่ยนโครงสร้างราคา)' },
  { id: 's3', ruleType: 'FVG_PD', label: '3. FVG ในโซน Discount / Premium' },
  { id: 's4', ruleType: 'MITIGATION', label: '4. Mitigation (ราคาย่อกลับมาทดสอบ FVG)' },
];

export default function App() {
  // Market & Timeframe State
  const [symbol, setSymbol] = useState('XAUUSD');
  const [tfMinutes, setTfMinutes] = useState(15);
  const [customTfInput, setCustomTfInput] = useState('');
  const [showCustomTf, setShowCustomTf] = useState(false);
  const [baseCandles, setBaseCandles] = useState([]);
  const [loading, setLoading] = useState(false);
  const [dataSourceLabel, setDataSourceLabel] = useState('Binance Live');
  const [chartType, setChartType] = useState('CANDLES');

  // Viewport State (Pan & Zoom)
  const [viewCount, setViewCount] = useState(90);
  const [viewOffset, setViewOffset] = useState(0); // candles from right edge

  // Bar Replay & Blind Backtest State
  const [isReplayMode, setIsReplayMode] = useState(false);
  const [selectingCutPoint, setSelectingCutPoint] = useState(false);
  const [cutTimestamp, setCutTimestamp] = useState(null);
  const [isPlaying, setIsPlaying] = useState(false);
  const [playSpeedMs, setPlaySpeedMs] = useState(700);
  const [blindMode, setBlindMode] = useState(false);
  const [showGoToDate, setShowGoToDate] = useState(false);
  const [goToDateStr, setGoToDateStr] = useState('');

  // Drawing Tools & Auto-Clear State
  const [activeTool, setActiveTool] = useState('CURSOR');
  const [drawings, setDrawings] = useState([]);
  const [draftDrawing, setDraftDrawing] = useState(null);
  const [toolbarExpanded, setToolbarExpanded] = useState(false);
  const [autoClearMode, setAutoClearMode] = useState('NONE'); // NONE | DAILY | TTL_24H

  // ICT Indicators Toggles
  const [ictToggles, setIctToggles] = useState({
    fvg: true,
    bos: true,
    cisd: true,
    ob: true,
    liq: true,
    pd: true,
  });
  const [showIctMenu, setShowIctMenu] = useState(false);

  // Checklist, Journal & Group Strategy State
  const [checklistSteps, setChecklistSteps] = useState(DEFAULT_CHECKLIST);
  const [journalEntries, setJournalEntries] = useState([]);
  const [tradeForm, setTradeForm] = useState({ side: 'LONG', entry: '', sl: '', tp: '', result: 'WIN', notes: '' });
  const [groupStrategies, setGroupStrategies] = useState([
    {
      id: 'strat-default-1',
      author: 'ICT Lead (กลุ่มเพื่อน)',
      name: 'London/NY Sweep + CISD + OTE FVG',
      steps: DEFAULT_CHECKLIST,
      drawings: []
    }
  ]);
  const [userName, setUserName] = useState('Trader_01');
  const [strategyNameInput, setStrategyNameInput] = useState('');

  // Responsive & UI Panels State
  const [activeTab, setActiveTab] = useState('checklist');
  const [sidebarOpen, setSidebarOpen] = useState(true);
  const [bottomSheetExpanded, setBottomSheetExpanded] = useState(false);
  const [isPortrait, setIsPortrait] = useState(typeof window !== 'undefined' ? window.innerHeight > window.innerWidth : false);

  const canvasRef = useRef(null);
  const fileInputRef = useRef(null);
  const dragStateRef = useRef({ isDragging: false, startX: 0, startOffset: 0 });
  const crosshairRef = useRef(null);

  // Detect orientation
  useEffect(() => {
    const onResize = () => setIsPortrait(window.innerHeight > window.innerWidth);
    window.addEventListener('resize', onResize);
    return () => window.removeEventListener('resize', onResize);
  }, []);

  // Fetch Real Historical Data from Binance Public API
  const fetchMarketData = useCallback(async (sym = symbol, targetTf = tfMinutes) => {
    setLoading(true);
    try {
      const pair = BINANCE_SYMBOLS[sym] || 'PAXGUSDT';
      const { intervalStr } = getClosestBinanceInterval(targetTf);
      const url = `https://api.binance.com/api/v3/klines?symbol=${pair}&interval=${intervalStr}&limit=1000`;
      const res = await fetch(url);
      if (!res.ok) throw new Error('API Error');
      const raw = await res.json();
      const formatted = raw.map(k => ({
        timestamp: Math.floor(k[0] / 1000),
        open: parseFloat(k[1]),
        high: parseFloat(k[2]),
        low: parseFloat(k[3]),
        close: parseFloat(k[4]),
        volume: parseFloat(k[5]),
      }));
      setBaseCandles(formatted);
      setDataSourceLabel(`Binance ${pair} (${intervalStr})`);
      setViewOffset(0);
    } catch (err) {
      console.error('Fetch failed:', err);
    } finally {
      setLoading(false);
    }
  }, [symbol, tfMinutes]);

  useEffect(() => {
    fetchMarketData(symbol, tfMinutes);
  }, [symbol, tfMinutes, fetchMarketData]);

  // Auto-Clear Drawings Effect
  useEffect(() => {
    if (autoClearMode === 'NONE') return;
    const now = Date.now();
    const todayStr = new Date().toISOString().slice(0, 10);
    setDrawings(prev => prev.filter(d => {
      if (d.isLocked) return true;
      if (autoClearMode === 'DAILY') {
        return new Date(d.createdAt).toISOString().slice(0, 10) === todayStr;
      }
      if (autoClearMode === 'TTL_24H') {
        return now - d.createdAt < 24 * 3600 * 1000;
      }
      return true;
    }));
  }, [autoClearMode]);

  // Resampled Candles & Strict No Look-Ahead Replay Filter
  const allResampledCandles = useMemo(() => resampleCandles(baseCandles, tfMinutes), [baseCandles, tfMinutes]);

  const visibleCandles = useMemo(() => {
    if (!isReplayMode || !cutTimestamp) return allResampledCandles;
    return allResampledCandles.filter(c => c.timestamp <= cutTimestamp);
  }, [allResampledCandles, isReplayMode, cutTimestamp]);

  const displayCandles = useMemo(() => {
    if (chartType === 'HEIKIN_ASHI') return computeHeikinAshi(visibleCandles);
    return visibleCandles;
  }, [visibleCandles, chartType]);

  // ICT Analysis & Sequential Auto-Checklist (Always from raw OHLC visibleCandles)
  const ictAnalysis = useMemo(() => analyzeICT(visibleCandles, tfMinutes), [visibleCandles, tfMinutes]);
  const evaluatedChecklist = useMemo(
    () => evaluateSequentialChecklist(checklistSteps, ictAnalysis, visibleCandles),
    [checklistSteps, ictAnalysis, visibleCandles]
  );

  // Replay Step Forward & Auto-Play Timer
  const stepForward = useCallback(() => {
    if (!isReplayMode || !cutTimestamp || !allResampledCandles.length) return;
    const idx = allResampledCandles.findIndex(c => c.timestamp >= cutTimestamp);
    if (idx >= 0 && idx < allResampledCandles.length - 1) {
      setCutTimestamp(allResampledCandles[idx + 1].timestamp);
    } else {
      setIsPlaying(false);
    }
  }, [isReplayMode, cutTimestamp, allResampledCandles]);

  useEffect(() => {
    if (!isPlaying) return;
    const timer = setInterval(stepForward, playSpeedMs);
    return () => clearInterval(timer);
  }, [isPlaying, playSpeedMs, stepForward]);

  // Random Blind Backtest Jump
  const triggerRandomBacktest = () => {
    if (allResampledCandles.length < 220) return;
    const minIdx = 60;
    const maxIdx = allResampledCandles.length - 160;
    const randomValue = crypto.getRandomValues(new Uint32Array(1))[0];
    const randIdx = minIdx + (randomValue % (maxIdx - minIdx + 1));
    setCutTimestamp(allResampledCandles[randIdx].timestamp);
    setIsReplayMode(true);
    setSelectingCutPoint(false);
    setIsPlaying(false);
    setBlindMode(true);
    setViewOffset(0);
  };

  // CSV Upload Handler
  const handleCSVUpload = (e) => {
    const file = e.target.files?.[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = (ev) => {
      const parsed = parseHistoricalCSV(ev.target.result);
      if (parsed.length > 0) {
        setBaseCandles(parsed);
        setDataSourceLabel(`CSV: ${file.name} (${parsed.length} bars)`);
        setIsReplayMode(false);
        setCutTimestamp(null);
        setViewOffset(0);
      }
    };
    reader.readAsText(file);
  };

  // Coordinate Conversion Helpers for Canvas
  const getSliceBounds = useCallback(() => {
    const total = displayCandles.length;
    const endIdx = Math.max(1, total - viewOffset);
    const startIdx = Math.max(0, endIdx - viewCount);
    return { startIdx, endIdx };
  }, [displayCandles.length, viewOffset, viewCount]);

  // Render Interactive HTML5 Chart Canvas
  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    const ctx = canvas.getContext('2d');
    const dpr = window.devicePixelRatio || 1;
    const rect = canvas.getBoundingClientRect();
    canvas.width = rect.width * dpr;
    canvas.height = rect.height * dpr;
    ctx.scale(dpr, dpr);

    const W = rect.width;
    const H = rect.height;
    const rightMargin = blindMode ? 18 : 64;
    const bottomMargin = blindMode ? 16 : 24;
    const chartW = W - rightMargin;
    const chartH = H - bottomMargin;

    // Background
    ctx.fillStyle = '#0b0e14';
    ctx.fillRect(0, 0, W, H);

    const { startIdx, endIdx } = getSliceBounds();
    const slice = displayCandles.slice(startIdx, endIdx);
    const rawSlice = visibleCandles.slice(startIdx, endIdx);
    if (!slice.length) return;

    let minP = Infinity;
    let maxP = -Infinity;
    for (const c of slice) {
      if (c.low < minP) minP = c.low;
      if (c.high > maxP) maxP = c.high;
    }
    const pad = (maxP - minP) * 0.1 || 1;
    minP -= pad;
    maxP += pad;

    const priceToY = (p) => chartH - ((p - minP) / (maxP - minP)) * chartH;
    const idxToX = (i) => ((i + 0.5) / slice.length) * chartW;
    const tsToX = (ts) => {
      const idx = slice.findIndex(c => c.timestamp >= ts);
      if (idx === -1) return ts < slice[0].timestamp ? 0 : chartW;
      return idxToX(idx);
    };

    // Grid lines
    ctx.strokeStyle = '#161b26';
    ctx.lineWidth = 1;
    for (let g = 1; g <= 5; g++) {
      const y = (chartH / 6) * g;
      ctx.beginPath();
      ctx.moveTo(0, y);
      ctx.lineTo(chartW, y);
      ctx.stroke();

      if (!blindMode) {
        const pVal = maxP - ((maxP - minP) * (g / 6));
        ctx.fillStyle = '#64748b';
        ctx.font = '10px monospace';
        ctx.fillText(pVal.toFixed(symbol === 'XAUUSD' ? 2 : 5), chartW + 6, y + 3);
      }
    }

    // Premium / Discount OTE Zone
    if (ictToggles.pd && ictAnalysis.dealingRange) {
      const dr = ictAnalysis.dealingRange;
      const yHigh = priceToY(dr.high);
      const yLow = priceToY(dr.low);
      const yEq = priceToY(dr.eq);
      const xStart = Math.max(0, tsToX(dr.startTs));

      ctx.fillStyle = 'rgba(239, 68, 68, 0.04)';
      ctx.fillRect(xStart, yHigh, chartW - xStart, yEq - yHigh);
      ctx.fillStyle = 'rgba(34, 197, 94, 0.04)';
      ctx.fillRect(xStart, yEq, chartW - xStart, yLow - yEq);

      // OTE Band
      const yOteTop = priceToY(dr.bullOteTop);
      const yOteBot = priceToY(dr.bullOteBottom);
      ctx.fillStyle = 'rgba(59, 130, 246, 0.08)';
      ctx.fillRect(xStart, yOteTop, chartW - xStart, yOteBot - yOteTop);

      ctx.strokeStyle = 'rgba(148, 163, 184, 0.35)';
      ctx.setLineDash([4, 4]);
      ctx.beginPath();
      ctx.moveTo(xStart, yEq);
      ctx.lineTo(chartW, yEq);
      ctx.stroke();
      ctx.setLineDash([]);
    }

    // ICT FVG Zones
    if (ictToggles.fvg) {
      for (const f of ictAnalysis.fvgs) {
        const x1 = tsToX(f.timestamp);
        const y1 = priceToY(f.top);
        const y2 = priceToY(f.bottom);
        ctx.fillStyle = f.direction === 'BULLISH' ? 'rgba(16, 185, 129, 0.14)' : 'rgba(244, 63, 94, 0.14)';
        ctx.fillRect(x1, y1, chartW - x1, Math.max(2, y2 - y1));
      }
    }

    // ICT Order Blocks
    if (ictToggles.ob) {
      for (const ob of ictAnalysis.obs) {
        const x1 = tsToX(ob.timestamp);
        const y1 = priceToY(ob.top);
        const y2 = priceToY(ob.bottom);
        ctx.strokeStyle = ob.direction === 'BULLISH' ? 'rgba(56, 189, 248, 0.5)' : 'rgba(251, 146, 60, 0.5)';
        ctx.strokeRect(x1, y1, chartW - x1, Math.max(2, y2 - y1));
      }
    }

    // Candles / Line / Area / Bars Rendering
    const candleW = Math.max(2, (chartW / slice.length) * 0.68);
    if (chartType === 'LINE' || chartType === 'AREA') {
      ctx.beginPath();
      slice.forEach((c, i) => {
        const x = idxToX(i);
        const y = priceToY(c.close);
        if (i === 0) ctx.moveTo(x, y);
        else ctx.lineTo(x, y);
      });
      ctx.strokeStyle = '#38bdf8';
      ctx.lineWidth = 2;
      ctx.stroke();

      if (chartType === 'AREA') {
        ctx.lineTo(idxToX(slice.length - 1), chartH);
        ctx.lineTo(idxToX(0), chartH);
        ctx.closePath();
        const grad = ctx.createLinearGradient(0, 0, 0, chartH);
        grad.addColorStop(0, 'rgba(56, 189, 248, 0.28)');
        grad.addColorStop(1, 'rgba(56, 189, 248, 0.0)');
        ctx.fillStyle = grad;
        ctx.fill();
      }
    } else {
      slice.forEach((c, i) => {
        const x = idxToX(i);
        const isUp = c.close >= c.open;
        const color = isUp ? '#10b981' : '#ef4444';
        const yOpen = priceToY(c.open);
        const yClose = priceToY(c.close);
        const yHigh = priceToY(c.high);
        const yLow = priceToY(c.low);

        ctx.strokeStyle = color;
        ctx.fillStyle = color;
        ctx.lineWidth = 1.2;

        // Wick
        ctx.beginPath();
        ctx.moveTo(x, yHigh);
        ctx.lineTo(x, yLow);
        ctx.stroke();

        if (chartType === 'BARS') {
          ctx.beginPath();
          ctx.moveTo(x - candleW / 2, yOpen);
          ctx.lineTo(x, yOpen);
          ctx.moveTo(x, yClose);
          ctx.lineTo(x + candleW / 2, yClose);
          ctx.stroke();
        } else {
          const top = Math.min(yOpen, yClose);
          const bodyH = Math.max(1.5, Math.abs(yClose - yOpen));
          if (chartType === 'HOLLOW' && isUp) {
            ctx.strokeRect(x - candleW / 2, top, candleW, bodyH);
          } else {
            ctx.fillRect(x - candleW / 2, top, candleW, bodyH);
          }
        }
      });
    }

    // Non-Overlapping ICT Labels (BOS, CISD, EQH/EQL)
    const drawBadge = (text, x, y, bg, fg) => {
      ctx.font = 'bold 9px sans-serif';
      const tw = ctx.measureText(text).width + 8;
      ctx.fillStyle = bg;
      ctx.fillRect(x - tw / 2, y - 7, tw, 13);
      ctx.fillStyle = fg;
      ctx.fillText(text, x - tw / 2 + 4, y + 3);
    };

    if (ictToggles.bos) {
      ictAnalysis.bos.forEach((b) => {
        const x1 = tsToX(b.startTs);
        const x2 = tsToX(b.timestamp);
        const y = priceToY(b.price);
        ctx.strokeStyle = b.direction === 'BULLISH' ? '#10b981' : '#ef4444';
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(x1, y);
        ctx.lineTo(x2, y);
        ctx.stroke();
        drawBadge('BOS', (x1 + x2) / 2, b.direction === 'BULLISH' ? y - 9 : y + 11, 'rgba(15,23,42,0.88)', ctx.strokeStyle);
      });
    }

    if (ictToggles.cisd) {
      ictAnalysis.cisd.forEach((c) => {
        const x = tsToX(c.timestamp);
        const y = priceToY(c.price);
        drawBadge('CISD', x + 14, c.direction === 'BULLISH' ? y - 14 : y + 16, 'rgba(30,41,59,0.92)', '#38bdf8');
      });
    }

    if (ictToggles.liq) {
      ictAnalysis.liquidity.forEach((l) => {
        const x = tsToX(l.endTs);
        const y = priceToY(l.price);
        drawBadge(`$$ ${l.type}`, x, l.type === 'EQH' ? y - 10 : y + 12, 'rgba(15,23,42,0.85)', '#facc15');
      });
    }

    // Render User Drawing Objects (Anchored to Timestamp & Price)
    const allObjects = draftDrawing ? [...drawings, draftDrawing] : drawings;
    for (const obj of allObjects) {
      if (obj.isHidden || !obj.points || obj.points.length < 2) continue;
      const p1 = obj.points[0];
      const p2 = obj.points[1];
      const x1 = tsToX(p1.timestamp);
      const y1 = priceToY(p1.price);
      const x2 = tsToX(p2.timestamp);
      const y2 = priceToY(p2.price);

      ctx.strokeStyle = obj.color || '#60a5fa';
      ctx.lineWidth = 1.5;

      if (obj.type === 'BOX') {
        ctx.fillStyle = 'rgba(96, 165, 250, 0.14)';
        ctx.fillRect(Math.min(x1, x2), Math.min(y1, y2), Math.abs(x2 - x1), Math.abs(y2 - y1));
        ctx.strokeRect(Math.min(x1, x2), Math.min(y1, y2), Math.abs(x2 - x1), Math.abs(y2 - y1));
      } else if (obj.type === 'TRENDLINE' || obj.type === 'RAY') {
        ctx.beginPath();
        ctx.moveTo(x1, y1);
        if (obj.type === 'RAY' && x2 !== x1) {
          const slope = (y2 - y1) / (x2 - x1);
          const endX = x2 > x1 ? chartW : 0;
          ctx.lineTo(endX, y1 + slope * (endX - x1));
        } else {
          ctx.lineTo(x2, y2);
        }
        ctx.stroke();
      } else if (obj.type === 'FIB') {
        const levels = [0, 0.5, 0.618, 0.705, 0.786, 1];
        levels.forEach((lvl) => {
          const py = y1 + (y2 - y1) * lvl;
          const isOte = lvl >= 0.618 && lvl <= 0.786;
          ctx.strokeStyle = isOte ? '#f59e0b' : 'rgba(148, 163, 184, 0.55)';
          ctx.beginPath();
          ctx.moveTo(Math.min(x1, x2), py);
          ctx.lineTo(Math.max(x1, x2), py);
          ctx.stroke();
          ctx.fillStyle = isOte ? '#fbbf24' : '#94a3b8';
          ctx.font = '9px monospace';
          ctx.fillText(`${lvl}`, Math.max(x1, x2) + 4, py + 3);
        });
      } else if (obj.type === 'LONG' || obj.type === 'SHORT') {
        const isLong = obj.type === 'LONG';
        const rr = 3;
        const risk = Math.abs(p1.price - p2.price);
        const tpPrice = isLong ? p1.price + risk * rr : p1.price - risk * rr;
        const yTp = priceToY(tpPrice);
        const boxW = Math.max(36, Math.abs(x2 - x1));
        ctx.fillStyle = 'rgba(16, 185, 129, 0.18)';
        ctx.fillRect(x1, Math.min(y1, yTp), boxW, Math.abs(yTp - y1));
        ctx.fillStyle = 'rgba(239, 68, 68, 0.18)';
        ctx.fillRect(x1, Math.min(y1, y2), boxW, Math.abs(y2 - y1));
        drawBadge(`R:R 1:${rr}`, x1 + boxW / 2, y1 - 8, '#0f172a', '#34d399');
      }
    }

    // X-Axis Time Labels (Hidden in Blind Mode)
    if (!blindMode) {
      ctx.fillStyle = '#64748b';
      ctx.font = '10px monospace';
      const step = Math.max(1, Math.floor(slice.length / 5));
      for (let i = 0; i < slice.length; i += step) {
        const d = new Date(slice[i].timestamp * 1000);
        const label = `${String(d.getUTCMonth() + 1).padStart(2, '0')}/${String(d.getUTCDate()).padStart(2, '0')} ${String(d.getUTCHours()).padStart(2, '0')}:${String(d.getUTCMinutes()).padStart(2, '0')}`;
        ctx.fillText(label, idxToX(i) - 24, chartH + 15);
      }
    }

    // Crosshair Overlay
    if (crosshairRef.current) {
      const { x, y } = crosshairRef.current;
      if (x <= chartW && y <= chartH) {
        ctx.strokeStyle = 'rgba(148, 163, 184, 0.45)';
        ctx.setLineDash([3, 3]);
        ctx.beginPath();
        ctx.moveTo(x, 0);
        ctx.lineTo(x, chartH);
        ctx.moveTo(0, y);
        ctx.lineTo(chartW, y);
        ctx.stroke();
        ctx.setLineDash([]);
      }
    }
  }, [displayCandles, visibleCandles, chartType, ictToggles, ictAnalysis, drawings, draftDrawing, blindMode, symbol, getSliceBounds]);

  // Pointer Events for Pan, Drawing & Selecting Replay Cut Point
  const getPointFromEvent = (e) => {
    const canvas = canvasRef.current;
    if (!canvas || !displayCandles.length) return null;
    const rect = canvas.getBoundingClientRect();
    const clientX = e.touches ? e.touches[0].clientX : e.clientX;
    const clientY = e.touches ? e.touches[0].clientY : e.clientY;
    const x = clientX - rect.left;
    const y = clientY - rect.top;

    const rightMargin = blindMode ? 18 : 64;
    const bottomMargin = blindMode ? 16 : 24;
    const chartW = rect.width - rightMargin;
    const chartH = rect.height - bottomMargin;

    const { startIdx, endIdx } = getSliceBounds();
    const slice = displayCandles.slice(startIdx, endIdx);
    if (!slice.length) return null;

    let minP = Infinity;
    let maxP = -Infinity;
    for (const c of slice) {
      if (c.low < minP) minP = c.low;
      if (c.high > maxP) maxP = c.high;
    }
    const pad = (maxP - minP) * 0.1 || 1;
    minP -= pad;
    maxP += pad;

    const ratioX = Math.max(0, Math.min(0.999, x / chartW));
    const idx = Math.floor(ratioX * slice.length);
    const price = maxP - (Math.max(0, Math.min(chartH, y)) / chartH) * (maxP - minP);
    return { x, y, timestamp: slice[idx].timestamp, price };
  };

  const handlePointerDown = (e) => {
    const pt = getPointFromEvent(e);
    if (!pt) return;

    if (selectingCutPoint) {
      setCutTimestamp(pt.timestamp);
      setIsReplayMode(true);
      setSelectingCutPoint(false);
      setViewOffset(0);
      return;
    }

    if (activeTool !== 'CURSOR') {
      const newObj = {
        id: `obj-${Date.now()}`,
        type: activeTool,
        points: [{ timestamp: pt.timestamp, price: pt.price }, { timestamp: pt.timestamp, price: pt.price }],
        isLocked: false,
        isHidden: false,
        createdAt: Date.now()
      };
      setDraftDrawing(newObj);
      return;
    }

    dragStateRef.current = {
      isDragging: true,
      startX: pt.x,
      startOffset: viewOffset
    };
  };

  const handlePointerMove = (e) => {
    const pt = getPointFromEvent(e);
    if (!pt) return;
    crosshairRef.current = { x: pt.x, y: pt.y };

    if (draftDrawing) {
      setDraftDrawing(prev => ({
        ...prev,
        points: [prev.points[0], { timestamp: pt.timestamp, price: pt.price }]
      }));
      return;
    }

    if (dragStateRef.current.isDragging && canvasRef.current) {
      const dx = pt.x - dragStateRef.current.startX;
      const pxPerBar = canvasRef.current.getBoundingClientRect().width / viewCount;
      const barShift = Math.round(dx / Math.max(2, pxPerBar));
      const maxOffset = Math.max(0, displayCandles.length - 10);
      setViewOffset(Math.max(0, Math.min(maxOffset, dragStateRef.current.startOffset + barShift)));
    }
  };

  const handlePointerUp = () => {
    if (draftDrawing) {
      setDrawings(prev => [...prev, draftDrawing]);
      setDraftDrawing(null);
      setActiveTool('CURSOR');
    }
    dragStateRef.current.isDragging = false;
  };

  const handleWheel = (e) => {
    e.preventDefault();
    const delta = e.deltaY > 0 ? 10 : -10;
    setViewCount(v => Math.max(20, Math.min(300, v + delta)));
  };

  // Save Trade + Replay Snapshot
  const handleSaveTradeAndReplay = () => {
    const entry = parseFloat(tradeForm.entry) || (visibleCandles.at(-1)?.close ?? 0);
    const sl = parseFloat(tradeForm.sl) || entry * 0.995;
    const tp = parseFloat(tradeForm.tp) || entry * 1.015;
    const rr = Math.abs(tp - entry) / Math.max(0.00001, Math.abs(entry - sl));

    const record = {
      id: `tr-${Date.now()}`,
      symbol,
      tfMinutes,
      side: tradeForm.side,
      entry,
      sl,
      tp,
      rr: rr.toFixed(2),
      result: tradeForm.result,
      notes: tradeForm.notes,
      cutTimestamp: isReplayMode ? cutTimestamp : visibleCandles.at(-1)?.timestamp,
      drawingsSnapshot: JSON.parse(JSON.stringify(drawings)),
      checklistSnapshot: JSON.parse(JSON.stringify(evaluatedChecklist)),
      savedAt: new Date().toLocaleString()
    };
    setJournalEntries(prev => [record, ...prev]);
    setTradeForm({ side: 'LONG', entry: '', sl: '', tp: '', result: 'WIN', notes: '' });
  };

  const loadReplaySnapshot = (rec) => {
    setSymbol(rec.symbol);
    setTfMinutes(rec.tfMinutes);
    if (rec.cutTimestamp) {
      setCutTimestamp(rec.cutTimestamp);
      setIsReplayMode(true);
    }
    setDrawings(JSON.parse(JSON.stringify(rec.drawingsSnapshot)));
    setViewOffset(0);
  };

  // Group Strategy Share / Deep Clone
  const handleSaveMyStrategy = () => {
    if (!strategyNameInput.trim()) return;
    const newStrat = {
      id: `strat-${Date.now()}`,
      author: userName,
      name: strategyNameInput.trim(),
      steps: JSON.parse(JSON.stringify(checklistSteps)),
      drawings: JSON.parse(JSON.stringify(drawings))
    };
    setGroupStrategies(prev => [newStrat, ...prev]);
    setStrategyNameInput('');
  };

  const handleCopyStrategy = (strat) => {
    setChecklistSteps(JSON.parse(JSON.stringify(strat.steps)));
    const clonedDrawings = JSON.parse(JSON.stringify(strat.drawings)).map(d => ({
      ...d,
      id: `copy-${crypto.randomUUID()}`
    }));
    setDrawings(prev => [...prev, ...clonedDrawings]);
    setActiveTab('checklist');
  };

  const exportStrategyJSON = (strat) => {
    const blob = new Blob([JSON.stringify(strat, null, 2)], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${strat.name.replace(/\s+/g, '_')}.json`;
    a.click();
  };

  // Standard Timeframes
  const TF_LIST = [
    { label: '1m', min: 1 }, { label: '5m', min: 5 }, { label: '15m', min: 15 },
    { label: '30m', min: 30 }, { label: '1H', min: 60 }, { label: '4H', min: 240 }, { label: '1D', min: 1440 }
  ];

  const checkedCount = evaluatedChecklist.filter(s => s.isChecked).length;

  return (
    <div className="flex flex-col h-screen w-screen bg-[#0b0e14] text-slate-100 overflow-hidden select-none">
      {/* =====================================================================
          TOP HEADER BAR (2 COMPACT ROWS ON MOBILE, SINGLE FLOW ON DESKTOP)
         ===================================================================== */}
      <header className="bg-[#111622] border-b border-slate-800/80 px-2 py-1.5 flex flex-col gap-1.5 z-20 shrink-0">
        {/* Row 1: Symbol, Timeframes (Horizontal Scroll), Replay & Random Blind Backtest */}
        <div className="flex items-center justify-between gap-1.5 overflow-x-auto no-scrollbar">
          <div className="flex items-center gap-1 shrink-0">
            <select
              value={symbol}
              onChange={(e) => setSymbol(e.target.value)}
              className="bg-slate-900 border border-slate-700 text-xs font-bold px-2 py-1 rounded text-amber-400 focus:outline-none"
            >
              <option value="XAUUSD">XAUUSD</option>
              <option value="EURUSD">EURUSD</option>
            </select>

            <div className="flex items-center bg-slate-900/90 rounded p-0.5 border border-slate-800">
              {TF_LIST.map((t) => (
                <button
                  key={t.min}
                  onClick={() => setTfMinutes(t.min)}
                  className={`px-1.5 py-0.5 text-[11px] font-medium rounded transition ${
                    tfMinutes === t.min ? 'bg-blue-600 text-white' : 'text-slate-400 hover:text-slate-200'
                  }`}
                >
                  {t.label}
                </button>
              ))}
              <button
                onClick={() => setShowCustomTf(!showCustomTf)}
                className="px-1.5 py-0.5 text-[11px] text-cyan-400 hover:bg-slate-800 rounded font-semibold"
                title="Custom Timeframe"
              >
                +TF
              </button>
            </div>

            {showCustomTf && (
              <div className="flex items-center gap-1 bg-slate-900 border border-cyan-700/60 px-1.5 py-0.5 rounded">
                <input
                  type="number"
                  min="1"
                  placeholder="นาที"
                  value={customTfInput}
                  onChange={(e) => setCustomTfInput(e.target.value)}
                  className="w-12 bg-transparent text-xs text-white focus:outline-none"
                />
                <button
                  onClick={() => {
                    const val = parseInt(customTfInput, 10);
                    if (val > 0) {
                      setTfMinutes(val);
                      setShowCustomTf(false);
                    }
                  }}
                  className="text-[10px] bg-cyan-600 px-1.5 py-0.5 rounded text-white font-bold"
                >
                  OK
                </button>
              </div>
            )}
          </div>

          <div className="flex items-center gap-1 shrink-0">
            <button
              onClick={triggerRandomBacktest}
              className="flex items-center gap-1 bg-purple-600/20 hover:bg-purple-600/30 border border-purple-500/50 text-purple-300 px-2 py-1 rounded text-[11px] font-semibold"
              title="สุ่มวาร์ปไปกราฟในอดีตแบบปิดวันที่"
            >
              <Shuffle className="w-3.5 h-3.5" />
              <span>สุ่มจุดเริ่ม Backtest</span>
            </button>

            <button
              onClick={() => {
                if (isReplayMode) {
                  setIsReplayMode(false);
                  setIsPlaying(false);
                  setCutTimestamp(null);
                  setBlindMode(false);
                } else {
                  setSelectingCutPoint(!selectingCutPoint);
                }
              }}
              className={`flex items-center gap-1 px-2 py-1 rounded text-[11px] font-semibold border transition ${
                isReplayMode || selectingCutPoint
                  ? 'bg-amber-500/20 border-amber-500 text-amber-300'
                  : 'bg-slate-800 border-slate-700 text-slate-300 hover:bg-slate-700'
              }`}
            >
              <Play className="w-3 h-3" />
              <span>{selectingCutPoint ? 'จิ้มแท่งตัดกราฟ...' : isReplayMode ? 'ออก Replay' : 'Replay'}</span>
            </button>
          </div>
        </div>

        {/* Row 2: Chart Types, ICT Menu, Sync/CSV & Panel Toggle */}
        <div className="flex items-center justify-between gap-1.5 text-[11px]">
          <div className="flex items-center gap-1 overflow-x-auto no-scrollbar">
            <select
              value={chartType}
              onChange={(e) => setChartType(e.target.value)}
              className="bg-slate-900 border border-slate-800 rounded px-1.5 py-0.5 text-slate-300 focus:outline-none"
            >
              <option value="CANDLES">Candles</option>
              <option value="HOLLOW">Hollow Candles</option>
              <option value="HEIKIN_ASHI">Heikin Ashi</option>
              <option value="LINE">Line</option>
              <option value="AREA">Area</option>
              <option value="BARS">Bars</option>
            </select>

            <div className="relative">
              <button
                onClick={() => setShowIctMenu(!showIctMenu)}
                className="flex items-center gap-1 bg-slate-900 border border-slate-800 hover:border-blue-500/50 px-2 py-0.5 rounded text-blue-400 font-medium"
              >
                <Layers className="w-3 h-3" />
                <span>ICT ({Object.values(ictToggles).filter(Boolean).length})</span>
              </button>
              {showIctMenu && (
                <div className="fixed left-2 top-20 bg-[#151c2c] border border-slate-700 rounded-lg p-2.5 shadow-2xl z-50 w-48 space-y-1.5">
                  <div className="text-[11px] font-bold text-slate-300 border-b border-slate-800 pb-1">ICT Indicators</div>
                  {[
                    ['fvg', 'FVG (Fair Value Gap)'],
                    ['bos', 'BOS (Break of Structure)'],
                    ['cisd', 'CISD / CHoCH'],
                    ['ob', 'Order Block (OB)'],
                    ['liq', 'Liquidity (EQH/EQL)'],
                    ['pd', 'Premium / Discount (OTE)']
                  ].map(([key, label]) => (
                    <label key={key} className="flex items-center gap-2 text-xs text-slate-300 cursor-pointer">
                      <input
                        type="checkbox"
                        checked={ictToggles[key]}
                        onChange={() => setIctToggles(p => ({ ...p, [key]: !p[key] }))}
                        className="accent-blue-500"
                      />
                      <span>{label}</span>
                    </label>
                  ))}
                </div>
              )}
            </div>

            <button
              onClick={() => fetchMarketData(symbol, tfMinutes)}
              className="flex items-center gap-1 bg-slate-900 border border-slate-800 hover:border-emerald-500/50 px-2 py-0.5 rounded text-emerald-400"
              title="Sync Latest Real Data"
            >
              <RefreshCw className={`w-3 h-3 ${loading ? 'animate-spin' : ''}`} />
              <span>Sync</span>
            </button>

            <button
              onClick={() => fileInputRef.current?.click()}
              className="flex items-center gap-1 bg-slate-900 border border-slate-800 hover:border-slate-600 px-2 py-0.5 rounded text-slate-300"
            >
              <Upload className="w-3 h-3" />
              <span>CSV</span>
            </button>
            <input ref={fileInputRef} type="file" accept=".csv,.tsv,.txt" onChange={handleCSVUpload} className="hidden" />
          </div>

          <div className="flex items-center gap-1.5 shrink-0">
            <span className="hidden sm:inline text-[10px] text-slate-500">{dataSourceLabel}</span>
            {!isPortrait && (
              <button
                onClick={() => setSidebarOpen(!sidebarOpen)}
                className="flex items-center gap-1 bg-slate-800 hover:bg-slate-700 px-2 py-0.5 rounded text-slate-300"
                title="ซ่อน/กางแผงด้านขวา"
              >
                {sidebarOpen ? <PanelRightClose className="w-3.5 h-3.5" /> : <PanelRightOpen className="w-3.5 h-3.5" />}
              </button>
            )}
          </div>
        </div>
      </header>

      {/* =====================================================================
          MAIN WORKSPACE: SPLIT VIEW (LANDSCAPE/IPAD) OR STACKED (PORTRAIT)
         ===================================================================== */}
      <div className={`flex-1 flex ${isPortrait ? 'flex-col' : 'flex-row'} overflow-hidden relative`}>
        {/* CHART AREA */}
        <div
          className={`relative bg-[#0b0e14] transition-all duration-200 ${
            isPortrait
              ? bottomSheetExpanded ? 'h-[35%]' : 'h-[62%]'
              : sidebarOpen ? 'w-[68%] lg:w-[72%]' : 'w-full'
          }`}
        >
          {/* Floating Collapsible Drawing Toolbar (Top-Left) */}
          <div className="absolute top-2 left-2 z-20 flex flex-col gap-1">
            <button
              onClick={() => setToolbarExpanded(!toolbarExpanded)}
              className="w-8 h-8 rounded-lg bg-[#151c2c]/90 border border-slate-700/80 flex items-center justify-center text-slate-200 shadow-lg hover:border-blue-500"
              title="เครื่องมือวาดกราฟ"
            >
              <Sliders className="w-4 h-4 text-blue-400" />
            </button>

            {toolbarExpanded && (
              <div className="bg-[#151c2c]/95 border border-slate-700/80 rounded-lg p-1 flex flex-col gap-1 shadow-xl backdrop-blur">
                {[
                  { id: 'CURSOR', icon: Crosshair, label: 'Cursor' },
                  { id: 'BOX', icon: Square, label: 'Box / Range' },
                  { id: 'TRENDLINE', icon: Minus, label: 'Trendline' },
                  { id: 'RAY', icon: ArrowUpRight, label: 'Ray' },
                  { id: 'FIB', icon: Activity, label: 'Fib OTE' },
                  { id: 'LONG', icon: TrendingUp, label: 'Long R:R' },
                  { id: 'SHORT', icon: ShieldAlert, label: 'Short R:R' },
                ].map((tool) => {
                  const Icon = tool.icon;
                  return (
                    <button
                      key={tool.id}
                      onClick={() => {
                        setActiveTool(tool.id);
                        if (isPortrait) setToolbarExpanded(false);
                      }}
                      className={`w-7 h-7 rounded flex items-center justify-center transition ${
                        activeTool === tool.id ? 'bg-blue-600 text-white' : 'text-slate-400 hover:bg-slate-800 hover:text-white'
                      }`}
                      title={tool.label}
                    >
                      <Icon className="w-3.5 h-3.5" />
                    </button>
                  );
                })}
              </div>
            )}
          </div>

          {/* Compact Zoom Controls (Top-Right, Non-Obstructive) */}
          <div className="absolute top-2 right-16 z-20 flex items-center gap-1 bg-[#151c2c]/85 border border-slate-800 rounded-md px-1 py-0.5">
            <button onClick={() => setViewCount(v => Math.max(20, v - 15))} className="p-1 text-slate-400 hover:text-white">
              <ZoomIn className="w-3.5 h-3.5" />
            </button>
            <button onClick={() => setViewCount(v => Math.min(300, v + 15))} className="p-1 text-slate-400 hover:text-white">
              <ZoomOut className="w-3.5 h-3.5" />
            </button>
            <button onClick={() => { setViewCount(90); setViewOffset(0); }} className="p-1 text-slate-400 hover:text-white">
              <RotateCcw className="w-3.5 h-3.5" />
            </button>
          </div>

          {/* Blind Mode Badge */}
          {blindMode && (
            <div className="absolute top-2 left-12 z-20 bg-purple-950/90 border border-purple-500/50 text-purple-200 text-[10px] px-2 py-1 rounded-md flex items-center gap-1.5">
              <EyeOff className="w-3 h-3 text-purple-400" />
              <span>BLIND BACKTEST (ซ่อนวันที่/ราคา)</span>
            </div>
          )}

          {/* Go To Date Modal */}
          {showGoToDate && (
            <div className="absolute top-12 left-1/2 -translate-x-1/2 z-30 bg-[#151c2c] border border-slate-700 p-3 rounded-xl shadow-2xl w-64 space-y-2">
              <div className="text-xs font-bold text-slate-200">เลือกวันที่/เวลาเริ่ม Replay</div>
              <input
                type="datetime-local"
                value={goToDateStr}
                onChange={(e) => setGoToDateStr(e.target.value)}
                className="w-full bg-slate-900 border border-slate-700 rounded px-2 py-1 text-xs text-white"
              />
              <div className="flex justify-end gap-1.5">
                <button onClick={() => setShowGoToDate(false)} className="px-2 py-1 text-xs text-slate-400">ยกเลิก</button>
                <button
                  onClick={() => {
                    const ts = Math.floor(new Date(goToDateStr).getTime() / 1000);
                    if (!isNaN(ts)) {
                      setCutTimestamp(ts);
                      setIsReplayMode(true);
                      setShowGoToDate(false);
                    }
                  }}
                  className="px-2.5 py-1 bg-blue-600 text-white rounded text-xs font-semibold"
                >
                  วาร์ปไปจุดนี้
                </button>
              </div>
            </div>
          )}

          {/* Interactive HTML5 Chart Canvas */}
          <canvas
            ref={canvasRef}
            onMouseDown={handlePointerDown}
            onMouseMove={handlePointerMove}
            onMouseUp={handlePointerUp}
            onMouseLeave={handlePointerUp}
            onTouchStart={handlePointerDown}
            onTouchMove={handlePointerMove}
            onTouchEnd={handlePointerUp}
            onWheel={handleWheel}
            className="w-full h-full block cursor-crosshair touch-none"
          />

          {/* Thumb-Friendly Floating Replay Control Bar */}
          {isReplayMode && (
            <div className="absolute bottom-3 left-1/2 -translate-x-1/2 z-20 bg-[#131926]/95 border border-slate-700/90 rounded-2xl px-2.5 py-1.5 shadow-2xl flex items-center gap-1.5 backdrop-blur max-w-[96vw] overflow-x-auto">
              <button
                onClick={triggerRandomBacktest}
                className="flex items-center gap-1 bg-purple-600/30 hover:bg-purple-600/50 text-purple-200 px-2.5 py-1.5 rounded-xl text-xs font-semibold shrink-0"
              >
                <Shuffle className="w-3.5 h-3.5" />
                <span>สุ่มใหม่</span>
              </button>

              <button
                onClick={() => setIsPlaying(!isPlaying)}
                className="flex items-center gap-1 bg-blue-600 hover:bg-blue-500 text-white px-3 py-1.5 rounded-xl text-xs font-bold shrink-0"
              >
                {isPlaying ? <Pause className="w-3.5 h-3.5" /> : <Play className="w-3.5 h-3.5" />}
                <span>{isPlaying ? 'หยุด' : 'เล่น'}</span>
              </button>

              <button
                onClick={stepForward}
                className="flex items-center gap-1 bg-slate-800 hover:bg-slate-700 text-slate-100 px-2.5 py-1.5 rounded-xl text-xs font-semibold shrink-0"
              >
                <SkipForward className="w-3.5 h-3.5 text-emerald-400" />
                <span>+1 แท่ง</span>
              </button>

              <button
                onClick={() => setBlindMode(!blindMode)}
                className={`flex items-center gap-1 px-2.5 py-1.5 rounded-xl text-xs font-semibold shrink-0 ${
                  blindMode ? 'bg-amber-500/20 text-amber-300 border border-amber-500/40' : 'bg-slate-800 text-slate-300'
                }`}
              >
                {blindMode ? <Eye className="w-3.5 h-3.5" /> : <EyeOff className="w-3.5 h-3.5" />}
                <span>{blindMode ? 'เฉลยเวลา/ราคา' : 'ซ่อนวันที่'}</span>
              </button>

              <button
                onClick={() => setShowGoToDate(!showGoToDate)}
                className="p-1.5 bg-slate-800 hover:bg-slate-700 text-slate-300 rounded-xl shrink-0"
                title="เลือกวันที่เอง"
              >
                <Calendar className="w-3.5 h-3.5" />
              </button>
            </div>
          )}
        </div>

        {/* ===================================================================
            SIDE / BOTTOM CONTROL PANEL (CHECKLIST, OBJECTS, JOURNAL, GROUP)
           =================================================================== */}
        {(isPortrait || sidebarOpen) && (
          <aside
            className={`bg-[#111622] border-slate-800 flex flex-col overflow-hidden transition-all duration-200 ${
              isPortrait
                ? `${bottomSheetExpanded ? 'h-[65%]' : 'h-[38%]'} border-t rounded-t-2xl shadow-2xl`
                : 'w-[32%] lg:w-[28%] border-l h-full'
            }`}
          >
            {/* Mobile Portrait Drag/Expand Handle + Tabs */}
            <div className="bg-[#151c2c] border-b border-slate-800 px-2 pt-1 pb-1.5 shrink-0">
              {isPortrait && (
                <button
                  onClick={() => setBottomSheetExpanded(!bottomSheetExpanded)}
                  className="w-full flex items-center justify-center py-0.5 text-slate-500 hover:text-slate-300"
                >
                  {bottomSheetExpanded ? <ChevronDown className="w-4 h-4" /> : <ChevronUp className="w-4 h-4" />}
                </button>
              )}

              <div className="grid grid-cols-4 gap-1">
                {[
                  { id: 'checklist', label: `Plan (${checkedCount}/${evaluatedChecklist.length})`, icon: CheckCircle2 },
                  { id: 'objects', label: `Objects (${drawings.length})`, icon: Layers },
                  { id: 'journal', label: 'Journal', icon: BookOpen },
                  { id: 'group', label: 'Group', icon: Users },
                ].map((tab) => {
                  const Icon = tab.icon;
                  return (
                    <button
                      key={tab.id}
                      onClick={() => setActiveTab(tab.id)}
                      className={`flex items-center justify-center gap-1 py-1.5 px-1 rounded-lg text-[11px] font-semibold transition ${
                        activeTab === tab.id ? 'bg-blue-600 text-white' : 'bg-slate-900/80 text-slate-400 hover:text-slate-200'
                      }`}
                    >
                      <Icon className="w-3 h-3 shrink-0" />
                      <span className="truncate">{tab.label}</span>
                    </button>
                  );
                })}
              </div>
            </div>

            {/* Tab Contents */}
            <div className="flex-1 overflow-y-auto p-3 space-y-3 text-xs">
              {/* TAB 1: SEQUENTIAL ICT AUTO-CHECKLIST */}
              {activeTab === 'checklist' && (
                <div className="space-y-2.5">
                  <div className="flex items-center justify-between">
                    <span className="font-bold text-slate-200 flex items-center gap-1">
                      <Sparkles className="w-3.5 h-3.5 text-blue-400" />
                      Sequential ICT Auto-Checklist
                    </span>
                    <span className={`px-2 py-0.5 rounded-full text-[10px] font-bold ${
                      checkedCount === evaluatedChecklist.length
                        ? 'bg-emerald-500/20 text-emerald-300 border border-emerald-500/40'
                        : 'bg-slate-800 text-slate-400'
                    }`}>
                      {checkedCount}/{evaluatedChecklist.length} ผ่านเงื่อนไข
                    </span>
                  </div>

                  <div className="space-y-2">
                    {evaluatedChecklist.map((step) => (
                      <div
                        key={step.id}
                        className={`p-2.5 rounded-xl border transition ${
                          step.isChecked
                            ? 'bg-emerald-950/25 border-emerald-500/40 text-emerald-100'
                            : 'bg-slate-900/70 border-slate-800 text-slate-400'
                        }`}
                      >
                        <div className="flex items-start gap-2">
                          {step.isChecked ? (
                            <CheckCircle2 className="w-4 h-4 text-emerald-400 shrink-0 mt-0.5" />
                          ) : (
                            <Circle className="w-4 h-4 text-slate-600 shrink-0 mt-0.5" />
                          )}
                          <div className="flex-1">
                            <div className="font-semibold leading-snug">{step.label}</div>
                            {step.isChecked && step.triggeredAt && (
                              <div className="text-[10px] text-emerald-400/90 mt-1 font-mono">
                                ✓ ยืนยันที่ราคา {step.triggerPrice?.toFixed(symbol === 'XAUUSD' ? 2 : 5)}
                                {!blindMode && ` • ${new Date(step.triggeredAt * 1000).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}`}
                              </div>
                            )}
                          </div>
                        </div>
                      </div>
                    ))}
                  </div>
                </div>
              )}

              {/* TAB 2: OBJECT TREE & AUTO-CLEAR */}
              {activeTab === 'objects' && (
                <div className="space-y-3">
                  <div className="flex items-center justify-between bg-slate-900 p-2 rounded-lg border border-slate-800">
                    <span className="text-slate-300 font-medium">Auto-Clear:</span>
                    <select
                      value={autoClearMode}
                      onChange={(e) => setAutoClearMode(e.target.value)}
                      className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-[11px] text-slate-200"
                    >
                      <option value="NONE">ปิด (เก็บถาวร)</option>
                      <option value="DAILY">Daily Reset (ล้างเมื่อขึ้นวันใหม่)</option>
                      <option value="TTL_24H">ล้างอัตโนมัติครบ 24 ชม.</option>
                    </select>
                  </div>

                  {drawings.length === 0 ? (
                    <div className="text-center text-slate-500 py-6">ยังไม่มีเส้นหรือกรอบที่วาดบนกราฟ</div>
                  ) : (
                    <div className="space-y-1.5">
                      {drawings.map((obj, idx) => (
                        <div key={obj.id} className="flex items-center justify-between bg-slate-900/90 border border-slate-800 px-2.5 py-2 rounded-lg">
                          <span className="font-semibold text-slate-200">#{idx + 1} {obj.type}</span>
                          <div className="flex items-center gap-1.5">
                            <button
                              onClick={() => setDrawings(ds => ds.map(d => d.id === obj.id ? { ...d, isHidden: !d.isHidden } : d))}
                              className="p-1 text-slate-400 hover:text-white"
                            >
                              {obj.isHidden ? <EyeOff className="w-3.5 h-3.5 text-amber-400" /> : <Eye className="w-3.5 h-3.5" />}
                            </button>
                            <button
                              onClick={() => setDrawings(ds => ds.map(d => d.id === obj.id ? { ...d, isLocked: !d.isLocked } : d))}
                              className="p-1 text-slate-400 hover:text-white"
                            >
                              {obj.isLocked ? <Lock className="w-3.5 h-3.5 text-emerald-400" /> : <Unlock className="w-3.5 h-3.5" />}
                            </button>
                            <button
                              onClick={() => setDrawings(ds => ds.filter(d => d.id !== obj.id || d.isLocked))}
                              className="p-1 text-rose-400 hover:text-rose-300"
                              title={obj.isLocked ? 'ปลดล็อกก่อนลบ' : 'ลบ'}
                            >
                              <Trash2 className="w-3.5 h-3.5" />
                            </button>
                          </div>
                        </div>
                      ))}
                    </div>
                  )}
                </div>
              )}

              {/* TAB 3: TRADE JOURNAL & SAVE REPLAY */}
              {activeTab === 'journal' && (
                <div className="space-y-3">
                  <div className="bg-slate-900/90 border border-slate-800 rounded-xl p-2.5 space-y-2">
                    <div className="font-bold text-slate-200">บันทึกไม้เทรด + Save Replay</div>
                    <div className="grid grid-cols-2 gap-1.5">
                      <select
                        value={tradeForm.side}
                        onChange={(e) => setTradeForm({ ...tradeForm, side: e.target.value })}
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      >
                        <option value="LONG">LONG (Buy)</option>
                        <option value="SHORT">SHORT (Sell)</option>
                      </select>
                      <select
                        value={tradeForm.result}
                        onChange={(e) => setTradeForm({ ...tradeForm, result: e.target.value })}
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      >
                        <option value="WIN">WIN</option>
                        <option value="LOSS">LOSS</option>
                        <option value="BE">Break Even</option>
                      </select>
                    </div>
                    <div className="grid grid-cols-3 gap-1.5">
                      <input
                        type="number"
                        placeholder="Entry"
                        value={tradeForm.entry}
                        onChange={(e) => setTradeForm({ ...tradeForm, entry: e.target.value })}
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      />
                      <input
                        type="number"
                        placeholder="SL"
                        value={tradeForm.sl}
                        onChange={(e) => setTradeForm({ ...tradeForm, sl: e.target.value })}
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      />
                      <input
                        type="number"
                        placeholder="TP"
                        value={tradeForm.tp}
                        onChange={(e) => setTradeForm({ ...tradeForm, tp: e.target.value })}
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      />
                    </div>
                    <input
                      type="text"
                      placeholder="โน้ตเหตุผลเข้าไม้ / จุดที่พลาด..."
                      value={tradeForm.notes}
                      onChange={(e) => setTradeForm({ ...tradeForm, notes: e.target.value })}
                      className="w-full bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                    />
                    <button
                      onClick={handleSaveTradeAndReplay}
                      className="w-full bg-emerald-600 hover:bg-emerald-500 text-white font-bold py-1.5 rounded-lg text-xs"
                    >
                      บันทึกออเดอร์ & Save Replay Snapshot
                    </button>
                  </div>

                  <div className="space-y-2">
                    {journalEntries.map((rec) => (
                      <div key={rec.id} className="bg-slate-900 border border-slate-800 rounded-xl p-2.5 space-y-1.5">
                        <div className="flex items-center justify-between">
                          <span className="font-bold text-slate-200">{rec.symbol} {rec.side} ({rec.tfMinutes}m)</span>
                          <span className={`px-1.5 py-0.5 rounded text-[10px] font-bold ${
                            rec.result === 'WIN' ? 'bg-emerald-500/20 text-emerald-300' : 'bg-rose-500/20 text-rose-300'
                          }`}>
                            {rec.result} • {rec.rr}R
                          </span>
                        </div>
                        {rec.notes && <p className="text-[11px] text-slate-400">{rec.notes}</p>}
                        <button
                          onClick={() => loadReplaySnapshot(rec)}
                          className="w-full bg-blue-600/20 hover:bg-blue-600/30 border border-blue-500/40 text-blue-300 py-1 rounded-lg text-[11px] font-semibold"
                        >
                          เปิดดู Replay Snapshot นี้
                        </button>
                      </div>
                    ))}
                  </div>
                </div>
              )}

              {/* TAB 4: GROUP STRATEGY ROOM & COPY STRATEGY */}
              {activeTab === 'group' && (
                <div className="space-y-3">
                  <div className="bg-slate-900/90 border border-slate-800 rounded-xl p-2.5 space-y-2">
                    <div className="font-bold text-slate-200">แชร์กลยุทธ์เข้าห้องกลุ่มเพื่อน</div>
                    <div className="grid grid-cols-2 gap-1.5">
                      <input
                        type="text"
                        value={userName}
                        onChange={(e) => setUserName(e.target.value)}
                        placeholder="ชื่อของคุณ"
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      />
                      <input
                        type="text"
                        value={strategyNameInput}
                        onChange={(e) => setStrategyNameInput(e.target.value)}
                        placeholder="ชื่อกลยุทธ์..."
                        className="bg-slate-800 border border-slate-700 rounded px-2 py-1 text-xs"
                      />
                    </div>
                    <button
                      onClick={handleSaveMyStrategy}
                      className="w-full bg-blue-600 hover:bg-blue-500 text-white font-bold py-1.5 rounded-lg text-xs flex items-center justify-center gap-1"
                    >
                      <Share2 className="w-3.5 h-3.5" />
                      <span>บันทึกและแชร์กลยุทธ์ + เส้นที่ตี</span>
                    </button>
                  </div>

                  <div className="space-y-2">
                    {groupStrategies.map((strat) => (
                      <div key={strat.id} className="bg-slate-900 border border-slate-800 rounded-xl p-2.5 space-y-2">
                        <div>
                          <div className="font-bold text-slate-100">{strat.name}</div>
                          <div className="text-[10px] text-slate-400">โดย {strat.author} • {strat.steps.length} เงื่อนไข • {strat.drawings.length} เส้น</div>
                        </div>
                        <div className="flex items-center gap-1.5">
                          <button
                            onClick={() => handleCopyStrategy(strat)}
                            className="flex-1 bg-emerald-600/20 hover:bg-emerald-600/30 border border-emerald-500/40 text-emerald-300 py-1 rounded-lg text-[11px] font-semibold flex items-center justify-center gap-1"
                          >
                            <Copy className="w-3 h-3" />
                            <span>Copy Strategy</span>
                          </button>
                          <button
                            onClick={() => exportStrategyJSON(strat)}
                            className="px-2.5 py-1 bg-slate-800 hover:bg-slate-700 text-slate-300 rounded-lg text-[11px] flex items-center gap-1"
                            title="Export JSON"
                          >
                            <Download className="w-3 h-3" />
                            <span>JSON</span>
                          </button>
                        </div>
                      </div>
                    ))}
                  </div>
                </div>
              )}
            </div>
          </aside>
        )}
      </div>
    </div>
  );
}
