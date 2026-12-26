/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Centered moments of uniform intervals

The squared centered L² seminorm agrees with the variance of the uniform law. For `U` uniform on
`[0, 1]` the file also gives the variance of `e^U` and its covariance with `U`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The squared centered L² seminorm of a uniform interval is its variance. -/
theorem eLpNorm_edist_add_div_two_two_uniformMeasure_sq {a b : ℝ} (hab : a ≤ b) :
    eLpNorm (fun x : ℝ ↦ edist ((a + b) / 2) x) 2 (uniformMeasure a b) ^ 2 =
      ENNReal.ofReal ((b - a) ^ 2 / 12) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [uniformMeasure_eq_zero_of_le]
  have hv := variance_id_uniformMeasure hab.le
  have hlp : MemLp id 2 (uniformMeasure a b) :=
    memLp_two_of_variance_ne_zero aestronglyMeasurable_id (by rw [hv]; positivity)
  rw [← hv, ofReal_variance hlp, aestronglyMeasurable_id.evariance_eq_eLpNorm_edist_integral_sq]
  simp only [id_eq, integral_id_uniformMeasure hab]

/-- The variance of `e^U` for `U` uniform on `[0, 1]`. -/
theorem variance_exp_uniformMeasure :
    variance Real.exp (uniformMeasure 0 1) = (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 := by
  have hm : MemLp Real.exp 2 (uniformMeasure 0 1) := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioc]
    exact Real.continuous_exp.memLp_restrict_Ioc 2
  have h₁ := mgf_id_uniformMeasure zero_le_one one_ne_zero
  have h₂ := mgf_id_uniformMeasure zero_le_one two_ne_zero
  simp only [mgf, id, one_mul, two_mul, Real.exp_add, mul_zero, mul_one, sub_zero,
    Real.exp_zero, div_one] at h₁ h₂
  rw [variance_eq_sub hm]
  have h₃ : Real.exp 2 = Real.exp 1 ^ 2 := by exact_mod_cast (Real.exp_one_pow 2).symm
  simp only [Pi.pow_apply, sq, h₁, h₂, h₃]

/-- The covariance of `e^U` and `U` for `U` uniform on `[0, 1]`. -/
theorem covariance_exp_id_uniformMeasure :
    covariance Real.exp id (uniformMeasure 0 1) = (3 - Real.exp 1) / 2 := by
  have hm {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 (uniformMeasure 0 1) := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioc]
    exact hg.memLp_restrict_Ioc 2
  have h₁ : ∫ x, Real.exp x ∂uniformMeasure 0 1 = Real.exp 1 - 1 := by
    simp [integral_uniformMeasure zero_le_one]
  have h₂ : ∫ x, Real.exp x * x ∂uniformMeasure 0 1 = 1 := by
    rw [integral_uniformMeasure zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ Real.exp x * (x - 1)) (f' := fun x ↦ Real.exp x * x)
      (fun x _ ↦ ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id' x).sub_const 1)).congr_deriv
        (by ring))
      ((Real.continuous_exp.mul continuous_id').intervalIntegrable _ _)]
    simp
  rw [covariance_eq_sub (hm Real.continuous_exp) (hm continuous_id)]
  simp only [Pi.mul_apply, id, h₁, h₂, integral_id_uniformMeasure zero_lt_one]
  ring

end TauCeti.Probability
