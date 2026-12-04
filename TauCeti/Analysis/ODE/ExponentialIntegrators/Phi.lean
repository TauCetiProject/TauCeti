/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Phi-functions for exponential integrators

In a complete real normed algebra, the functions `phi` satisfy the recurrence
`phi k X = (1 / k!) • 1 + X * phi (k + 1) X`, which is used in exponential-integrator method steps.
The integral defining `phi` at successor indices also transfers an exponential growth bound
to a scalar `phi` bound and hence to a factorial bound.

See Hochbruck and Ostermann, *Exponential integrators* (2010), equations (2.10) and (2.11).
-/

public section

open MeasureTheory NormedSpace

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- At index zero, `phi` is the exponential. At index `k + 1`, it is the integral
of the exponential along the line from `X` to zero, weighted by `θ ^ k / k!`.
For an incomplete algebra, the integral is zero by the convention for the Bochner integral. -/
def phi : ℕ → A → A
  | 0, X => exp X
  | k + 1, X => ∫ θ in (0 : ℝ)..1, (θ ^ k / (k.factorial : ℝ)) • exp ((1 - θ) • X)

/-- At index zero, `phi` is the normed-algebra exponential. -/
@[simp] theorem phi_zero (X : A) : phi 0 X = exp X := by simp only [phi]

/-- At a successor index, `phi` is the weighted exponential integral over the unit interval. -/
theorem phi_succ (k : ℕ) (X : A) :
    phi (k + 1) X =
      ∫ θ in (0 : ℝ)..1, (θ ^ k / (k.factorial : ℝ)) • exp ((1 - θ) • X) := by simp only [phi]

/-- In a complete real normed algebra, `phi k` at zero is the reciprocal of `k!` times the unit. -/
@[simp] theorem phi_apply_zero [CompleteSpace A] (k : ℕ) :
    phi k (0 : A) = ((k.factorial : ℝ)⁻¹) • (1 : A) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [phi_succ]
    simp only [smul_zero, NormedSpace.exp_zero]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv, one_mul]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The recurrence for `phi` in a complete real normed algebra, with multiplication by `X`
on the left; no invertibility of `X` is required. -/
theorem phi_eq_inv_factorial_smul_one_add_mul [CompleteSpace A] (k : ℕ) (X : A) :
    phi k X = ((k.factorial : ℝ)⁻¹) • (1 : A) + X * phi (k + 1) X := by
  let weight (t : ℝ) := t ^ k / (k.factorial : ℝ)
  let weightDeriv (t : ℝ) := (k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ)
  let kernel (t : ℝ) := exp ((1 - t) • X)
  have hw (t : ℝ) : HasDerivAt weight (weightDeriv t) t :=
    (hasDerivAt_pow k t).div_const _
  have he (t : ℝ) : HasDerivAt kernel (-(X * kernel t)) t :=
    (hasDerivAt_exp_smul_const' X (1 - t)).comp_const_sub 1 t
  have hc : Continuous kernel := continuous_iff_continuousAt.mpr fun t ↦ (he t).continuousAt
  have hi : IntervalIntegrable (fun t ↦ weight t • kernel t) volume 0 1 :=
    (((continuous_id.pow k).div_const _).smul hc).intervalIntegrable _ _
  have hwd : Continuous weightDeriv := (continuous_const.mul (continuous_id.pow _)).div_const _
  have hmul :
      (∫ t in (0 : ℝ)..1, X * (weight t • kernel t)) = X * phi (k + 1) X := by
    simpa only [ContinuousLinearMap.mul_apply', phi_succ] using
      (ContinuousLinearMap.mul ℝ A X).intervalIntegral_comp_comm hi
  have htop : weight 1 • kernel 1 = ((k.factorial : ℝ)⁻¹) • (1 : A) := by
    simp only [weight, kernel, one_pow, one_div, sub_self, zero_smul, exp_zero]
  have hprev : weight 0 • kernel 0 + (∫ t in (0 : ℝ)..1, weightDeriv t • kernel t) = phi k X := by
    cases k with
    | zero =>
      simp only [weight, weightDeriv, kernel, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul, sub_zero, Nat.cast_zero, zero_mul, zero_smul,
        intervalIntegral.integral_zero, add_zero, phi_zero]
    | succ k =>
      have hfactor (t : ℝ) : ((k + 1 : ℕ) : ℝ) * t ^ k / ((k + 1).factorial : ℝ) =
          t ^ k / (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
      simp only [weight, weightDeriv, kernel, zero_pow (Nat.succ_ne_zero k), zero_div, zero_smul,
        zero_add, Nat.add_sub_cancel, hfactor, phi_succ]
  have hparts : -(X * phi (k + 1) X) = ((k.factorial : ℝ)⁻¹) • (1 : A) - phi k X := by
    simpa only [smul_neg, ← mul_smul_comm, intervalIntegral.integral_neg, hmul, htop,
      sub_sub, hprev] using
      intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := 0) (b := 1)
        (fun t _ ↦ hw t) (fun t _ ↦ he t)
        (hwd.intervalIntegrable _ _) ((continuous_const.mul hc).neg.intervalIntegrable _ _)
  rw [← sub_neg_eq_add, hparts, sub_sub_cancel]

/-- An exponential bound along the segment from zero to `X` bounds `phi (k + 1) X`
by the corresponding scalar `phi` at the growth rate. See Hochbruck and Ostermann,
*Exponential integrators* (2010), Lemma 2.4, for boundedness under a growth estimate. -/
theorem norm_phi_succ_le (k : ℕ) (X : A) {M ω : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • X)‖ ≤ M * Real.exp (ω * s)) :
    ‖phi (k + 1) X‖ ≤ M * phi (k + 1) ω := by
  have hcont : Continuous fun t : ℝ ↦ M * (t ^ k / (k.factorial : ℝ) *
      Real.exp ((1 - t) * ω)) := by fun_prop
  rw [phi_succ, phi_succ, ← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ ?_) (hcont.intervalIntegrable _ _)
  have ht₀ : 0 ≤ t := ht.1.le
  have hs : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht₀⟩
  have hw : 0 ≤ t ^ k / (k.factorial : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hw, mul_left_comm M]
  simpa only [mul_comm (1 - t) ω] using mul_le_mul_of_nonneg_left (h _ hs) hw

/-- An exponential bound along the segment from zero to `X` bounds `phi (k + 1) X`
by the maximum of the scalar exponential bound divided by `(k + 1)!`. -/
theorem norm_phi_succ_le_exp (k : ℕ) (X : A) {M ω : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • X)‖ ≤ M * Real.exp (ω * s)) :
    ‖phi (k + 1) X‖ ≤ M * Real.exp (max ω 0) / ((k + 1).factorial : ℝ) := by
  have hM : 0 ≤ M := by
    have h₀ : ‖exp ((0 : ℝ) • X)‖ ≤ M := by
      simpa only [mul_zero, Real.exp_zero, mul_one] using h 0 ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans h₀
  have hconst (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖exp (s • X)‖ ≤ (M * Real.exp (max ω 0)) * Real.exp (0 * s) := by
    have hrate : ω * s ≤ max ω 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left ω 0) hs.1).trans
        (mul_le_of_le_one_right (le_max_right ω 0) hs.2)
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      (h s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hM)
  simpa only [phi_apply_zero, smul_eq_mul, mul_one, div_eq_mul_inv] using
    norm_phi_succ_le k X hconst

end TauCeti.ExponentialIntegrators
