/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.SpecialFunctions.Log.Limits

/-!
# Logarithmic time scales for random graph processes

The edge clocks of `TauCeti.RandomGraph.clocks` take values in the unit interval, while the
interesting events of a random graph process on `n` vertices happen at times of order
`log n / n`. The time `TauCeti.RandomGraph.logTime a b n` is `(a log n + b) / n` projected onto
`[0, 1]`, with real division (so `n = 0` gives the time `0`) and `log 0 = 0`. It tends to `0`
(`TauCeti.RandomGraph.tendsto_logTime`).

For `0 < a` the projection is eventually inactive
(`TauCeti.RandomGraph.eventually_coe_logTime`), so eventually
`n * logTime a b n = a log n + b` (`TauCeti.RandomGraph.eventually_natCast_mul_logTime`), and
`n * logTime a b n - a log n` tends to `b`
(`TauCeti.RandomGraph.tendsto_natCast_mul_logTime_sub_mul_log`). For all `a` and `b`, eventually
`n * logTime a b n` is at least `a' log n`, for every fixed `a' < a`
(`TauCeti.RandomGraph.eventually_mul_log_le_natCast_mul_logTime`).

The coefficient `a = 1` is critical. As `n → ∞`, the difference `n * logTime a b n - log n` tends to
`-∞` for `a < 1` (`TauCeti.RandomGraph.tendsto_natCast_mul_logTime_sub_log_atBot`), to `b` for
`a = 1` (by the previous limit) and to `∞` for `1 < a`
(`TauCeti.RandomGraph.tendsto_natCast_mul_logTime_sub_log_atTop`).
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

/-- Without the logarithm, `logTime 0 b n` is the edge probability of a sparse random graph, the
number `b / n` clipped to `[0, 1]`. -/
@[simp]
theorem logTime_zero_left (b : ℝ) (n : ℕ) : logTime 0 b n = edgeProb b n := by
  rw [logTime, edgeProb_def, zero_mul, zero_add]

/-- When `(a log n + b) / n` already lies in `[0, 1]`, it is the value of `logTime a b n`. -/
theorem coe_logTime_of_mem {a b : ℝ} {n : ℕ} (h : (a * log n + b) / n ∈ Icc (0 : ℝ) 1) :
    (logTime a b n : ℝ) = (a * log n + b) / n := by
  rw [logTime, projIcc_of_mem _ h]

/-- For all coefficients `a` and `b`, the time `logTime a b n` tends to `0`. -/
theorem tendsto_logTime (a b : ℝ) : Tendsto (logTime a b) atTop (𝓝 0) := by
  have h := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt.tendsto.comp
    ((tendsto_mul_log_add_div_atTop a b).comp tendsto_natCast_atTop_atTop)
  rw [projIcc_left, Icc.mk_zero] at h
  exact h.congr fun n => by rw [logTime, Function.comp_apply, Function.comp_apply]

/-- For a positive coefficient of `log n`, the projection defining `logTime a b n` is eventually
inactive. -/
theorem eventually_coe_logTime {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (logTime a b n : ℝ) = (a * log n + b) / n := by
  have hlog : Tendsto (fun n : ℕ => a * log n + b) atTop atTop :=
    tendsto_atTop_add_const_right _ b <|
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [hlog.eventually_ge_atTop 0,
    ((tendsto_mul_log_add_div_atTop a b).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_le_nhds zero_lt_one)] with n h0 h1
  exact coe_logTime_of_mem ⟨div_nonneg h0 n.cast_nonneg, h1⟩

/-- For a positive coefficient of `log n`, eventually `n * logTime a b n = a log n + b`. -/
theorem eventually_natCast_mul_logTime {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * logTime a b n = a * log n + b := by
  filter_upwards [eventually_coe_logTime ha b, eventually_gt_atTop 0] with n h hn
  rw [h, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

/-- For a positive coefficient of `log n`, `n * logTime a b n - a log n` tends to `b`. -/
theorem tendsto_natCast_mul_logTime_sub_mul_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * logTime a b n - a * log n) atTop (𝓝 b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_natCast_mul_logTime ha b] with n h
  rw [h, add_sub_cancel_left]

/-- For `a' < a`, eventually `a' log n ≤ n * logTime a b n`, whatever the value of `b`. -/
theorem eventually_mul_log_le_natCast_mul_logTime {a a' : ℝ} (haa' : a' < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, a' * log n ≤ n * logTime a b n := by
  rcases le_or_gt a 0 with ha | ha
  · exact .of_forall fun n ↦ (mul_nonpos_of_nonpos_of_nonneg (haa'.le.trans ha)
      (log_natCast_nonneg n)).trans (mul_nonneg n.cast_nonneg (nonneg _))
  filter_upwards [eventually_natCast_mul_logTime ha b,
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.2 haa')).eventually_ge_atTop (-b)] with n hn hlog
  simp only [Function.comp_apply] at hlog
  rw [hn]
  linarith

/-- Below the critical coefficient, `a < 1`, `n * logTime a b n - log n` tends to `-∞`. -/
theorem tendsto_natCast_mul_logTime_sub_log_atBot {a : ℝ} (ha : a < 1) (b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * logTime a b n - log n) atTop atBot := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (a - 1) * log n + b) atTop atBot :=
    tendsto_atBot_add_const_right _ b (hlog.const_mul_atTop_of_neg (sub_neg.2 ha))
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [hlog.eventually_ge_atTop (-M), h.eventually_le_atBot M, eventually_gt_atTop 0]
    with n h1 h2 hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : (n : ℝ) * logTime a b n ≤ max 0 (a * log n + b) := by
    rw [coe_logTime, mul_max_of_nonneg _ _ hn'.le, mul_zero]
    refine max_le_max le_rfl ((mul_le_mul_of_nonneg_left (min_le_right _ _) hn'.le).trans_eq ?_)
    rw [mul_div_cancel₀ _ hn'.ne']
  rw [sub_le_iff_le_add]
  exact hle.trans (max_le (by linarith) (by linarith))

/-- Above the critical coefficient, `1 < a`, `n * logTime a b n - log n` tends to `∞`. -/
theorem tendsto_natCast_mul_logTime_sub_log_atTop {a : ℝ} (ha : 1 < a) (b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * logTime a b n - log n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (a - 1) * log n + b) atTop atTop :=
    tendsto_atTop_add_const_right _ b
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.2 ha))
  refine h.congr' ?_
  filter_upwards [eventually_natCast_mul_logTime (one_pos.trans ha) b] with n h
  rw [h]
  ring

end TauCeti.RandomGraph
