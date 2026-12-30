/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Algebra.Order.Group.Bounds

/-!
# Variance bounds for bounded random variables

For an almost everywhere measurable random variable with values in `[0, b]` almost surely under a
probability measure, `TauCeti.variance_le_mul_integral_of_ae_mem_Icc` bounds its variance by `b`
times its mean. For an almost everywhere measurable function of oscillation at most `c`, Popoviciu's
inequality bounds the variance by `(c / 2) ^ 2` (`AEMeasurable.variance_le_sq_of_abs_sub_le`).
-/

public section

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The variance of a variable with values in `[0, b]`.** If `X` is almost everywhere measurable
and `0 ≤ X ≤ b` almost surely under a probability measure, then `Var X ≤ b E X`. -/
theorem TauCeti.variance_le_mul_integral_of_ae_mem_Icc [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {b : ℝ} (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 b) (hXm : AEMeasurable X μ) :
    variance X μ ≤ b * μ[X] := by
  have h0 : 0 ≤ μ[X] := integral_nonneg_of_ae (hX.mono fun _ h ↦ h.1)
  calc variance X μ ≤ (b - μ[X]) * (μ[X] - 0) := variance_le_sub_mul_sub hX hXm
    _ ≤ b * μ[X] := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ h0) h0

/-- **Popoviciu's inequality for the oscillation.** On a probability space the variance of an almost
everywhere measurable function of oscillation at most `c` is at most `(c / 2) ^ 2`. -/
theorem AEMeasurable.variance_le_sq_of_abs_sub_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (hX : AEMeasurable X μ) (hc : ∀ x y, |X x - X y| ≤ c) : Var[X; μ] ≤ (c / 2) ^ 2 := by
  simpa using variance_le_sq_of_bounded (ae_of_all μ (TauCeti.mem_Icc_iInf_of_abs_sub_le hc)) hX
