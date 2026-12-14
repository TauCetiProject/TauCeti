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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Phi-functions for exponential integrators

In a complete real normed algebra, the functions `phi` satisfy the recurrence
`phi k X = (1 / k!) • 1 + X * phi (k + 1) X`, which is used in exponential-integrator method steps.
The integral defining `phi` at successor indices also transfers an exponential growth bound
to a scalar `phi` bound and hence to a factorial bound.
Each `phi k Y` commutes with every element that commutes with `Y`. On `ℝ`, each `phi k` is
positive and monotone, `phi 1 x = (exp x - 1) / x` and `phi 2 x = (exp x - 1 - x) / x ^ 2` for
`x ≠ 0`, and `phi (k + 1) x ≤ exp (max x 0) / (k + 1)!`.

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

/-- In a complete real normed algebra, `phi k` at zero is the reciprocal of `k!` times the unit. -/
@[simp] theorem phi_apply_zero [CompleteSpace A] (k : ℕ) :
    phi k (0 : A) = ((k.factorial : ℝ)⁻¹) • (1 : A) := by
  simpa only [zero_mul, add_zero] using phi_eq_inv_factorial_smul_one_add_mul k (0 : A)

/-- If `X` commutes with `Y`, then `X` commutes with each `phi k Y`. -/
theorem _root_.Commute.phi_right {X Y : A} (h : Commute X Y) (k : ℕ) :
    Commute X (phi k Y) := by
  cases k with
  | zero => simpa only [phi_zero] using h.exp_right
  | succ k =>
    by_cases hA : CompleteSpace A
    · have hi : IntervalIntegrable
          (fun θ : ℝ ↦ (θ ^ k / (k.factorial : ℝ)) • exp ((1 - θ) • Y)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hl := (ContinuousLinearMap.mul ℝ A X).intervalIntegral_comp_comm hi
      have hr := ((ContinuousLinearMap.mul ℝ A).flip X).intervalIntegral_comp_comm hi
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
      rw [Commute, SemiconjBy, phi_succ, ← hl, ← hr]
      exact intervalIntegral.integral_congr fun θ _ ↦
        ((h.smul_right (1 - θ)).exp_right.smul_right _).eq
    · rw [phi_succ, intervalIntegral, integral_of_not_completeSpace hA,
        integral_of_not_completeSpace hA, sub_zero]
      exact Commute.zero_right X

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

/-! ### Real arguments -/

section Real

/-- On `ℝ`, `phi (k + 1) x` is the integral of `θ ^ k / k! * exp ((1 - θ) * x)` over `[0, 1]`. -/
theorem phi_succ_real (k : ℕ) (x : ℝ) :
    phi (k + 1) x = ∫ θ in (0 : ℝ)..1, θ ^ k / (k.factorial : ℝ) * Real.exp ((1 - θ) * x) := by
  simp only [phi_succ, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

/-- Each `phi k` is positive on `ℝ`. -/
theorem phi_pos (k : ℕ) (x : ℝ) : 0 < phi k x := by
  cases k with
  | zero => simpa only [phi_zero, ← Real.exp_eq_exp_ℝ] using Real.exp_pos x
  | succ k =>
    rw [phi_succ_real]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun θ hθ ↦ mul_pos (div_pos (pow_pos hθ.1 k) (Nat.cast_pos.2 k.factorial_pos))
        (Real.exp_pos _)) zero_lt_one

/-- Each `phi k` is monotone on `ℝ`. -/
theorem monotone_phi (k : ℕ) : Monotone (phi k : ℝ → ℝ) := by
  intro x y hxy
  cases k with
  | zero => simpa only [phi_zero, ← Real.exp_eq_exp_ℝ] using Real.exp_monotone hxy
  | succ k =>
    rw [phi_succ_real, phi_succ_real]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ ↦ ?_
    have h₀ : 0 ≤ θ := hθ.1
    have h₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
    gcongr

/-- On `ℝ`, `phi 1 x = (exp x - 1) / x` for `x ≠ 0`. -/
theorem phi_one_eq_div {x : ℝ} (hx : x ≠ 0) : phi 1 x = (Real.exp x - 1) / x := by
  have h := phi_eq_inv_factorial_smul_one_add_mul 0 x
  simp only [phi_zero, ← Real.exp_eq_exp_ℝ, Nat.factorial_zero, Nat.cast_one, inv_one,
    smul_eq_mul, mul_one, zero_add] at h
  rw [eq_div_iff hx]
  linear_combination -h

/-- On `ℝ`, `phi 2 x = (exp x - 1 - x) / x ^ 2` for `x ≠ 0`. -/
theorem phi_two_eq_div {x : ℝ} (hx : x ≠ 0) :
    phi 2 x = (Real.exp x - 1 - x) / x ^ 2 := by
  have h₀ : phi 1 x * x = Real.exp x - 1 := by rw [phi_one_eq_div hx, div_mul_cancel₀ _ hx]
  have h₁ := phi_eq_inv_factorial_smul_one_add_mul 1 x
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, smul_eq_mul, mul_one] at h₁
  rw [eq_div_iff (pow_ne_zero 2 hx)]
  linear_combination h₀ - x * h₁

/-- On `ℝ`, `phi (k + 1) x ≤ exp (max x 0) / (k + 1)!`. -/
theorem phi_succ_le_exp_max_div (k : ℕ) (x : ℝ) :
    phi (k + 1) x ≤ Real.exp (max x 0) / ((k + 1).factorial : ℝ) := by
  have h := norm_phi_succ_le_exp k x (M := 1) (ω := x) fun s _ ↦ by
    simp only [smul_eq_mul, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul, mul_comm s x, le_refl]
  simpa only [Real.norm_of_nonneg (phi_pos _ _).le, one_mul] using h

end Real

end TauCeti.ExponentialIntegrators
