/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Basic
public import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Variation of an exponential along a ray

Apply the derivative of the exponential at `t • x` to `t • y`, then translate the result
back to the identity on the right. This gives the integral from zero to `t` of the
conjugates of `y` by the exponential line. In particular, the derivative in time is
the conjugate at the endpoint.
-/

public section

open NormedSpace MeasureTheory

namespace TauCeti

attribute [local instance] normedAlgebraRatOfReal

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The right translate of the variation along an exponential line is the integral
of the conjugates of the initial variation. This also holds for negative time. -/
theorem fderiv_exp_smul_mul_exp_neg_eq_integral (x y : R) (t : ℝ) :
    fderiv ℝ exp (t • x) (t • y) * exp (-(t • x)) =
      ∫ s in (0 : ℝ)..t, exp (s • x) * y * exp (-(s • x)) := by
  let F (s : ℝ) := exp (s • x) * y * exp (-(s • x))
  have hs := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1) F t t
  rw [mul_one, sub_self, mul_zero, sub_zero] at hs
  rw [map_smul, smul_mul_assoc, fderiv_exp, expFDeriv_apply_eq_integral, ← hs]
  congr 1
  let L := (ContinuousLinearMap.mul ℝ R).flip (exp (-(t • x)))
  have hi : IntervalIntegrable
      (fun u : ℝ ↦ exp ((1 - u) • t • x) * y * exp (u • t • x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (L.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  have hc := (((Commute.refl x).smul_left (u * t)).smul_right t).neg_right
  simp only [L, F, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    smul_smul, sub_mul, one_mul]
  rw [mul_assoc _ (exp _) (exp _), ← exp_add_of_commute hc, mul_comm u t,
    ← sub_eq_add_neg, ← sub_smul, ← neg_smul, neg_sub]

/-- The time derivative of the right translate of the exponential variation
is the conjugate of the perturbation at the current time. -/
theorem hasDerivAt_fderiv_exp_smul_mul_exp_neg (x y : R) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ exp (s • x) (s • y) * exp (-(s • x)))
      (exp (t • x) * y * exp (-(t • x))) t := by
  simp_rw [fderiv_exp_smul_mul_exp_neg_eq_integral]
  have hc : Continuous (fun s : ℝ ↦ exp (s • x) * y * exp (-(s • x))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end TauCeti
