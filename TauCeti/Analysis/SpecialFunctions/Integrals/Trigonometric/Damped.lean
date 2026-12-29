/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponentially damped sine and cosine over `[0, R]`

For every real `s` and `R`,

* `∫ t in 0..R, exp (-(t s)) cos t = (s - exp (-(R s)) (s cos R - sin R)) / (1 + s²)`;
* `∫ t in 0..R, exp (-(t s)) sin t = (1 - exp (-(R s)) (s sin R + cos R)) / (1 + s²)`.

Both follow from the fundamental theorem of calculus. For `s > 0` and `R → ∞` they tend to the
Laplace transforms `s / (1 + s²)` and `1 / (1 + s²)`.

The two evaluations adapt B. Braams's `integral_exp_mul_cos` and `integral_exp_mul_sin` in
`lean-DLMF`, `DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean`.

## Main results

* `Real.integral_exp_neg_mul_mul_cos`, `Real.integral_exp_neg_mul_mul_sin`.
-/

public section

namespace Real

private theorem integral_exp_neg_mul_mul_of_deriv (s R : ℝ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (-f t) t) :
    ∫ t in (0 : ℝ)..R, exp (-(t * s)) * f t =
      (g 0 + s * f 0 - exp (-(R * s)) * (g R + s * f R)) / (1 + s ^ 2) := by
  have : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  have hs : (1 + s ^ 2) ≠ 0 := by positivity
  have hd (t : ℝ) : HasDerivAt (fun t ↦ -(exp (-(t * s)) * (g t + s * f t)) / (1 + s ^ 2))
      (exp (-(t * s)) * f t) t := by
    have h := ((((hasDerivAt_id' t).mul_const s).neg.exp).mul
      ((hg t).add ((hf t).const_mul s))).neg.div_const (1 + s ^ 2)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply] at h
    convert h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t ↦ exp (-(t * s)) * f t).intervalIntegrable _ _)]
  simp only [zero_mul, neg_zero, exp_zero]
  ring

/-- The exponentially damped cosine integral over `[0, R]`:
`∫ t in 0..R, exp (-(t s)) cos t = (s - exp (-(R s)) (s cos R - sin R)) / (1 + s²)`. -/
theorem integral_exp_neg_mul_mul_cos (s R : ℝ) :
    ∫ t in (0 : ℝ)..R, exp (-(t * s)) * cos t =
      (s - exp (-(R * s)) * (s * cos R - sin R)) / (1 + s ^ 2) := by
  simpa [sub_eq_add_neg, add_comm] using integral_exp_neg_mul_mul_of_deriv s R
    (f := cos) (g := fun t ↦ -sin t) hasDerivAt_cos (fun t ↦ (hasDerivAt_sin t).neg)

/-- The exponentially damped sine integral over `[0, R]`:
`∫ t in 0..R, exp (-(t s)) sin t = (1 - exp (-(R s)) (s sin R + cos R)) / (1 + s²)`. -/
theorem integral_exp_neg_mul_mul_sin (s R : ℝ) :
    ∫ t in (0 : ℝ)..R, exp (-(t * s)) * sin t =
      (1 - exp (-(R * s)) * (s * sin R + cos R)) / (1 + s ^ 2) := by
  simpa [add_comm] using integral_exp_neg_mul_mul_of_deriv s R hasDerivAt_sin hasDerivAt_cos

end Real
