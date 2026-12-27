/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Logarithmic time scales for random graph processes

The edge clocks of `TauCeti.RandomGraph.clocks` take values in the unit interval, while the
interesting events of a random graph process on `n` vertices happen at times of order
`log n / n`. The time `TauCeti.RandomGraph.logTime a b n` is `(a log n + b) / n` projected onto
`[0, 1]`, with real division (so `n = 0` gives the time `0`) and `log 0 = 0`. For `a = 0` it is the
time `b / n` of the sparse regime, and `n * logTime 0 b n` tends to `b` for `0 ≤ b`
(`TauCeti.RandomGraph.tendsto_natCast_mul_logTime_zero`).

For `0 < a` the projection is eventually inactive
(`TauCeti.RandomGraph.eventually_coe_logTime`), so eventually
`n * logTime a b n = a log n + b` (`TauCeti.RandomGraph.eventually_natCast_mul_logTime`).
-/

public section

open Filter Real Set Topology unitInterval

namespace TauCeti.RandomGraph

/-- The time `(a log n + b) / n` projected onto the unit interval. -/
noncomputable def logTime (a b : ℝ) (n : ℕ) : I :=
  projIcc 0 1 zero_le_one ((a * log n + b) / n)

/-- The value of `logTime a b n` is `(a log n + b) / n` clipped to `[0, 1]`. -/
theorem coe_logTime (a b : ℝ) (n : ℕ) :
    (logTime a b n : ℝ) = max 0 (min 1 ((a * log n + b) / n)) :=
  coe_projIcc _ _ _ _

/-- When `(a log n + b) / n` already lies in `[0, 1]`, it is the value of `logTime a b n`. -/
theorem coe_logTime_of_mem {a b : ℝ} {n : ℕ} (h : (a * log n + b) / n ∈ Icc (0 : ℝ) 1) :
    (logTime a b n : ℝ) = (a * log n + b) / n := by
  rw [logTime, projIcc_of_mem _ h]

/-- In the sparse regime `b / n`, with `0 ≤ b`, `n * logTime 0 b n` tends to `b`. -/
theorem tendsto_natCast_mul_logTime_zero {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (n : ℝ) * logTime 0 b n) atTop (𝓝 b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b, eventually_gt_atTop 0]
    with n hn h0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h0
  have h : (0 * log n + b) / n = b / n := by rw [zero_mul, zero_add]
  rw [coe_logTime_of_mem (h ▸ ⟨by positivity, (div_le_one hn0).2 hn⟩), h,
    mul_div_cancel₀ _ hn0.ne']

/-- For a positive coefficient of `log n`, the projection defining `logTime a b n` is eventually
inactive. -/
theorem eventually_coe_logTime {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (logTime a b n : ℝ) = (a * log n + b) / n := by
  have hlog : Tendsto (fun n : ℕ => a * log n + b) atTop atTop :=
    tendsto_atTop_add_const_right _ b <|
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have hdiv : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto (fun n : ℕ => (a * log n + b) / n) atTop (𝓝 0) := by
    have := ((hdiv.comp tendsto_natCast_atTop_atTop).const_mul a).add
      (tendsto_const_div_atTop_nhds_zero_nat b)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, add_div, mul_div_assoc]
  filter_upwards [hlog.eventually_ge_atTop 0, hlim.eventually (eventually_le_nhds zero_lt_one)]
    with n h0 h1
  exact coe_logTime_of_mem ⟨div_nonneg h0 n.cast_nonneg, h1⟩

/-- For a positive coefficient of `log n`, eventually `n * logTime a b n = a log n + b`. -/
theorem eventually_natCast_mul_logTime {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * logTime a b n = a * log n + b := by
  filter_upwards [eventually_coe_logTime ha b, eventually_gt_atTop 0] with n h hn
  rw [h, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

end TauCeti.RandomGraph
