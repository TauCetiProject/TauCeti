/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalising scale for the law of the iterated logarithm

This file defines the normalising function `TauCeti.iteratedLogScale v = √(2 v log log v)` for
the law of the iterated logarithm and establishes its basic vanishing, positivity, quotient,
monotonicity, and divergence properties.

## Main declarations

* `TauCeti.iteratedLogScale`: the normalising scale `√(2 v log log v)`.
* `TauCeti.iteratedLogScale_zero`: `iteratedLogScale 0 = 0`.
* `TauCeti.iteratedLogScale_eq_zero_of_mem_Icc`: `iteratedLogScale v = 0` for
  `v ∈ [exp (-1), exp 1]`.
* `TauCeti.sq_iteratedLogScale`: `iteratedLogScale v ^ 2 = 2 * v * log (log v)` for `exp 1 ≤ v`.
* `TauCeti.iteratedLogScale_pos`: strict positivity on `(exp 1, ∞)`.
* `TauCeti.iteratedLogScale_le_iteratedLogScale`: monotonicity on `[exp 1, ∞)`.
* `TauCeti.iteratedLogScale_div_self`: `iteratedLogScale v / v = √2 / √(v / log (log v))` for
  `0 ≤ v`.
* `TauCeti.tendsto_iteratedLogScale_atTop`: divergence of `iteratedLogScale` to `∞`.
-/

public section

noncomputable section

open Filter Real Set

namespace TauCeti

/-- The normalising function `√(2 v log log v)` of the law of the iterated logarithm, using
Mathlib's totalised `Real.log` and `Real.sqrt`. On `v ≥ 0`, it is positive for `v > exp 1` and
vanishes at `v = 0` and on `[exp (-1), exp 1]`. -/
def iteratedLogScale (v : ℝ) : ℝ :=
  √(2 * v * log (log v))

/-- The defining formula of `TauCeti.iteratedLogScale`. -/
theorem iteratedLogScale_def (v : ℝ) :
    iteratedLogScale v = √(2 * v * log (log v)) := (rfl)

/-- The normalising scale `iteratedLogScale` vanishes at zero. -/
@[simp]
theorem iteratedLogScale_zero : iteratedLogScale 0 = 0 := by
  simp [iteratedLogScale]

/-- On `[exp (-1), exp 1]`, `iteratedLogScale` vanishes. -/
theorem iteratedLogScale_eq_zero_of_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (exp (-1)) (exp 1)) :
    iteratedLogScale v = 0 := by
  have hv0 : 0 < v := (exp_pos (-1)).trans_le hv.1
  have hlo : -1 ≤ log v := by simpa using log_le_log (exp_pos (-1)) hv.1
  have hhi : log v ≤ 1 := by simpa using log_le_log hv0 hv.2
  have hlog2 : log (log v) ≤ 0 := by
    rw [← log_abs]
    exact log_nonpos (abs_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩)
  exact sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog2)

/-- The normalising scale `iteratedLogScale v` is always nonnegative. -/
@[simp]
theorem iteratedLogScale_nonneg (v : ℝ) : 0 ≤ iteratedLogScale v :=
  sqrt_nonneg _

/-- For `exp 1 ≤ v`, the square of `iteratedLogScale v` is `2 * v * log (log v)`. -/
theorem sq_iteratedLogScale {v : ℝ} (hv : exp 1 ≤ v) :
    iteratedLogScale v ^ 2 = 2 * v * log (log v) := by
  have hv0 : 0 ≤ v := (exp_pos 1).le.trans hv
  have hlog1 : 1 ≤ log v := by simpa using log_le_log (exp_pos 1) hv
  have hlog2 : 0 ≤ log (log v) := log_nonneg hlog1
  rw [iteratedLogScale_def, sq_sqrt (by positivity)]

/-- For `exp 1 < v`, `iteratedLogScale v` is strictly positive. -/
theorem iteratedLogScale_pos {v : ℝ} (hv : exp 1 < v) : 0 < iteratedLogScale v := by
  have hv0 : 0 < v := (exp_pos 1).trans hv
  have hlog1 : 1 < log v := by simpa using log_lt_log (exp_pos 1) hv
  have hlog2 : 0 < log (log v) := log_pos hlog1
  exact sqrt_pos.mpr (by positivity)

/-- On `[exp 1, ∞)`, `iteratedLogScale` is monotone. -/
theorem iteratedLogScale_le_iteratedLogScale {u v : ℝ} (hu : exp 1 ≤ u) (huv : u ≤ v) :
    iteratedLogScale u ≤ iteratedLogScale v := by
  have hu0 : 0 < u := (exp_pos 1).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : 1 ≤ log u := by simpa using log_le_log (exp_pos 1) hu
  have hlogv : log u ≤ log v := log_le_log hu0 huv
  have hlog2u : 0 ≤ log (log u) := log_nonneg hlogu
  have hlog2 : log (log u) ≤ log (log v) := log_le_log (by linarith) hlogv
  refine sqrt_le_sqrt ?_
  gcongr

/-- For `0 ≤ v`, `iteratedLogScale v / v = √2 / √(v / log (log v))`. -/
theorem iteratedLogScale_div_self {v : ℝ} (hv : 0 ≤ v) :
    iteratedLogScale v / v = √2 / √(v / log (log v)) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp
  rcases le_or_gt (log (log v)) 0 with hlog | hlog
  · have h1 : 2 * v * log (log v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
    have h2 : v / log (log v) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hv_pos.le hlog
    rw [iteratedLogScale_def, sqrt_eq_zero_of_nonpos h1, sqrt_eq_zero_of_nonpos h2,
      zero_div, div_zero]
  · rw [div_eq_div_iff hv_pos.ne' (sqrt_pos.mpr (div_pos hv_pos hlog)).ne',
      iteratedLogScale_def, ← sqrt_mul (by positivity)]
    have heq : 2 * v * log (log v) * (v / log (log v)) = 2 * v ^ 2 := by
      field_simp [hlog.ne']
    rw [heq, sqrt_mul (by positivity), sqrt_sq hv_pos.le]

/-- As `v → ∞`, `iteratedLogScale v → ∞`. -/
theorem tendsto_iteratedLogScale_atTop : Tendsto iteratedLogScale atTop atTop := by
  refine tendsto_sqrt_atTop.comp ?_
  have h2 : Tendsto (fun v : ℝ ↦ 2 * v) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun v : ℝ ↦ log (log v)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  exact h2.atTop_mul_atTop₀ hlog

end TauCeti
