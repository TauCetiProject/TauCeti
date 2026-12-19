/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The derivatives of a characteristic function are bounded by the absolute moments

Let `μ` be a measure on a real inner product space with a finite absolute moment of order
`n`. The `n`-th derivative of its characteristic function at `t`, in the directions `x₁, …, xₙ`, is
`Iⁿ ∫ ⟪y, x₁⟫ ⋯ ⟪y, xₙ⟫ exp (i ⟪y, t⟫) ∂μ`. So its norm is at most the absolute moment
`∫ ‖y‖ ^ n ∂μ`, uniformly in `t`.
If `μ` is infinite, its characteristic function is zero by convention, and the bound is trivial.

## Main results

* `MeasureTheory.norm_iteratedFDeriv_charFun_le`: the bound above.
* `MeasureTheory.norm_iteratedDeriv_charFun_le`: the same on the real line.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

/-- For a measure on a real inner product space with a finite absolute moment of order `n`,
the norm of the `n`-th derivative of the characteristic function is at most that moment. -/
theorem norm_iteratedFDeriv_charFun_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {n : ℕ} (hμ : MemLp id n μ) (t : E) :
    ‖iteratedFDeriv ℝ n (charFun μ) t‖ ≤ ∫ y, ‖y‖ ^ n ∂μ := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · have hzero : charFun μ = fun _ ↦ 0 := funext fun s ↦ integral_undef fun h ↦ hfin <|
      (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 <|
        h.norm.congr (.of_forall fun y ↦ Complex.norm_exp_ofReal_mul_I _)
    rw [hzero, iteratedFDeriv_fun_zero, norm_zero]
    positivity
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x ↦ ?_
  rw [iteratedFDeriv_charFun hμ]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hμ.integrable_norm_pow'.mul_const _) (.of_forall fun y ↦ ?_)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_prod]
  calc ∏ i, ‖⟪y, x i⟫‖ ≤ ∏ i, ‖y‖ * ‖x i‖ := by
        gcongr with i
        exact norm_inner_le_norm _ _
    _ = ‖y‖ ^ n * ∏ i, ‖x i‖ := by simp [Finset.prod_mul_distrib]

/-- For a measure on `ℝ` with a finite absolute moment of order `n`, the `n`-th derivative
of the characteristic function is bounded by that moment. -/
theorem norm_iteratedDeriv_charFun_le {μ : Measure ℝ} {n : ℕ}
    (hμ : MemLp id n μ) (t : ℝ) : ‖iteratedDeriv n (charFun μ) t‖ ≤ ∫ x, |x| ^ n ∂μ := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
    norm_iteratedFDeriv_charFun_le hμ t

end MeasureTheory
