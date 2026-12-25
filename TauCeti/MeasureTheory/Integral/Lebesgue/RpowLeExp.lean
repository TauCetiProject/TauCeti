/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Powers of a norm are bounded by its exponential, pointwise and integrated

For `0 ≤ q` and `0 < σ`, the power `‖v‖ ^ q` is at most `(q / σ) ^ q exp (σ ‖v‖)`. Integrating this
bounds the lower Lebesgue integral of `‖g‖ ^ q` by a multiple of that of `exp (σ ‖g‖)`, for every
measure and every function `g`, measurable or not.

## Main results

* `TauCeti.enorm_rpow_le_ofReal_mul_ofReal_exp`: the pointwise bound, in `ℝ≥0∞`.
* `TauCeti.lintegral_enorm_rpow_le_ofReal_mul_lintegral_ofReal_exp`: the integrated bound.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α E : Type*} [SeminormedAddCommGroup E] {q σ : ℝ}

/-- For `0 ≤ q` and `0 < σ`, the power `‖v‖ ^ q` is at most `(q / σ) ^ q exp (σ ‖v‖)`, as an
inequality in `ℝ≥0∞`. -/
theorem enorm_rpow_le_ofReal_mul_ofReal_exp (v : E) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ‖v‖ₑ ^ q ≤ ENNReal.ofReal ((q / σ) ^ q) * ENNReal.ofReal (Real.exp (σ * ‖v‖)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [abs_norm, abs_of_pos hσ] using
    ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖v‖ hq hσ.ne'

/-- For `0 ≤ q` and `0 < σ`, the lower Lebesgue integral of `‖g‖ ^ q` is at most `(q / σ) ^ q` times
that of `exp (σ ‖g‖)`, for every measure and every function `g`, measurable or not. -/
theorem lintegral_enorm_rpow_le_ofReal_mul_lintegral_ofReal_exp [MeasurableSpace α] {μ : Measure α}
    (g : α → E) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((q / σ) ^ q) * ∫⁻ x, ENNReal.ofReal (Real.exp (σ * ‖g x‖)) ∂μ :=
  (lintegral_mono fun x ↦ enorm_rpow_le_ofReal_mul_ofReal_exp (g x) hq hσ).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

end TauCeti
