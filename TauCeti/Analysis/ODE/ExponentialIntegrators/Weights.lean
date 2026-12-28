/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.Phi
public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialRK2
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Phi-function weights on a time step

The polynomially weighted exponential integral on a step from `t` to `t + h` is
`h • phi (k + 1) (h • X)`. This identifies the weights in exponential integrators
with phi-functions, including steps of length zero and negative steps.

For bounded operators we also evaluate the weight on a vector and express the
exponential Euler step using `phi 1` and the correction of the second-order exponential
Runge–Kutta step using `phi 2`.

See M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19**
(2010), 209–286, equations (2.10), (2.11), and (2.29), and Example 2.18, the family (2.39)
with `c₂ = 1`, for the second-order step.
-/

public section

noncomputable section

open MeasureTheory NormedSpace

namespace TauCeti.ExponentialIntegrators

/-- The normalized polynomial weight of an exponential over a time step is a
phi-function. The identity holds for either orientation of the interval, and at
`h = 0`; it does not require completeness of the algebra. -/
theorem integral_pow_smul_exp_eq_smul_phi
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (k : ℕ) (t h : ℝ) (X : A) :
    (∫ r in t..t + h, (((r - t) / h) ^ k / (k.factorial : ℝ)) •
      exp ((t + h - r) • X)) = h • phi (k + 1) (h • X) := by
  by_cases hh : h = 0
  · simp [hh]
  · have hweight (θ : ℝ) : (t + h * θ - t) / h = θ := by
      field_simp
      ring
    have hexp (θ : ℝ) : t + h - (t + h * θ) = (1 - θ) * h := by ring
    simpa only [mul_zero, add_zero, mul_one, hweight, hexp, mul_smul, phi_succ] using
      (intervalIntegral.smul_integral_comp_add_mul
        (fun r : ℝ ↦ (((r - t) / h) ^ k / (k.factorial : ℝ)) •
          exp ((t + h - r) • X)) h t (a := 0) (b := 1)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Evaluating the polynomially weighted operator exponential integral on a vector
computes the action of the corresponding phi-function weight. -/
theorem integral_pow_smul_exp_apply_eq_smul_phi
    (k : ℕ) (t h : ℝ) (A : E →L[ℝ] E) (v : E) :
    (∫ r in t..t + h, (((r - t) / h) ^ k / (k.factorial : ℝ)) •
      exp ((t + h - r) • A) v) = h • phi (k + 1) (h • A) v := by
  by_cases hE : CompleteSpace E
  swap
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 fun _ ↦ hE inferInstance
    have hA : ¬ CompleteSpace (E →L[ℝ] E) := by
      rwa [SeparatingDual.completeSpace_continuousLinearMap_iff]
    simp [phi_succ, intervalIntegral, integral_of_not_completeSpace hE,
      integral_of_not_completeSpace hA]
  have hi : IntervalIntegrable
      (fun r : ℝ ↦ (((r - t) / h) ^ k / (k.factorial : ℝ)) •
        exp ((t + h - r) • A)) volume t (t + h) := by
    apply Continuous.intervalIntegrable
    exact (((continuous_id.sub continuous_const).div_const h).pow k |>.div_const _).smul
      (exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
  have heq := congrArg (fun B : E →L[ℝ] E ↦ B v)
    (integral_pow_smul_exp_eq_smul_phi k t h A)
  rw [ContinuousLinearMap.intervalIntegral_apply hi v] at heq
  simpa only [smul_apply] using heq

/-- With a constant bounded generator and unit weight, exponential Euler has the
usual phi-function formula, for every real step size. -/
theorem _root_.ContinuousLinearMap.expEulerStep_exp_smul
    (A : E →L[ℝ] E) (F : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    expEulerStep (fun t s ↦ exp ((t - s) • A)) (fun _ ↦ 1) F t u h =
      exp (h • A) u + h • phi 1 (h • A) (F t u) := by
  rw [expEulerStep_def]
  simp only [add_sub_cancel_left, one_smul]
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul] using
    congrArg (exp (h • A) u + ·)
      (integral_pow_smul_exp_apply_eq_smul_phi 0 t h A (F t u))

/-- With a constant bounded generator `A` and unit weight, the second-order exponential
Runge–Kutta step corrects the exponential Euler predictor
`v = exp (h • A) u + h • phi 1 (h • A) (F t u)` (`ContinuousLinearMap.expEulerStep_exp_smul`) by
`h • phi 2 (h • A) (F (t + h) v - F t u)`, for every real step size `h`. -/
theorem _root_.ContinuousLinearMap.expRK2Step_exp_smul
    (A : E →L[ℝ] E) (F : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    expRK2Step (fun t s ↦ exp ((t - s) • A)) (fun _ ↦ 1) F t u h =
      expEulerStep (fun t s ↦ exp ((t - s) • A)) (fun _ ↦ 1) F t u h +
        h • phi 2 (h • A)
          (F (t + h) (expEulerStep (fun t s ↦ exp ((t - s) • A)) (fun _ ↦ 1) F t u h) -
            F t u) := by
  rw [expRK2Step_def]
  simp only [one_smul, map_smul]
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.reduceAdd] using
    congrArg (expEulerStep (fun t s ↦ exp ((t - s) • A)) (fun _ ↦ 1) F t u h + ·)
      (integral_pow_smul_exp_apply_eq_smul_phi 1 t h A _)

end TauCeti.ExponentialIntegrators
