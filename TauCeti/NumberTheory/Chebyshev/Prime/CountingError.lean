/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
public import TauCeti.NumberTheory.Chebyshev.PsiSubTheta
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Equivalent prime-counting error bounds

At the square-root scale the errors in the Chebyshev functions `ψ` and `θ` cost two
logarithms exactly when the error in the prime-counting function costs one. We prove
this for both the offset and the unoffset logarithmic integral.

The finite-interval estimates take the constant `C` for the error in `ψ` to `C + 4` for `θ`
and `2 * C + 16` for `π`, uniformly in every exponent at least one half.

For the passage between `θ` and `π`, the square root can be replaced by a weight which is
nondecreasing and positive on a tail. Use Abel summation in each direction, splitting
the integral at the point from which the assumed bound holds. The initial interval contributes
a constant.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open TauCeti.Real (logIntegral)

/-- Transfer a prime-power estimate to a prime-counting estimate with an explicit
constant independent of the exponent. Only the interval up to the cutoff is needed. -/
theorem abs_primeCounting_sub_logIntegral_le_of_abs_psi_sub_self_le {σ C x : ℝ}
    (hσ : 1 / 2 ≤ σ) (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |ψ t - t| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ (2 * C + 16) * x ^ σ * Real.log x := by
  have hσ₀ : 0 ≤ σ := by linarith
  have hx₁ := one_lt_two.le.trans hx
  have hpow := Real.one_le_rpow hx₁ hσ₀
  have hC : 0 ≤ C := by
    have hn := (abs_nonneg _).trans (h 2 ⟨le_rfl, hx⟩)
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  refine (abs_primeCounting_sub_logIntegral_le_of_abs_theta_sub_self_le hx (M := (C + 4) * x ^ σ)
    ?_).trans ?_
  · intro t ht
    have ht₀ := two_pos.trans_le ht.1
    refine (abs_theta_sub_self_le_of_abs_psi_sub_self_le hσ ht₀.le (h t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht₀.le ht.2 hσ₀) (by positivity)) (sq_nonneg _)
  · have hl := Real.one_half_le_log_of_two_le hx
    have h₂ : 2 / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith [Real.one_half_le_log_of_two_le (le_refl 2)]
    linarith [le_mul_of_one_le_left (Real.log_nonneg hx₁) hpow]

/-- Abel summation saves one logarithm on passing from the error in `θ` to the
prime-counting error. For example, one may take `w x = x ^ α` with `0 ≤ α`. -/
theorem primeCounting_sub_logIntegral_isBigO_of_theta_sub_self {w : ℝ → ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (h : (fun x ↦ θ x - x) =O[atTop] (fun x ↦ w x * Real.log x ^ 2)) :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x ↦ w x * Real.log x) := by
  obtain ⟨C, -, hb⟩ := isBigO_iff'.mp h
  have hd : ∀ᶠ x in atTop, |θ x - x| ≤ C * w x * Real.log x ^ 2 := by
    filter_upwards [hb, hw₁] with x hx hwx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ w x * Real.log x ^ 2 by positivity), ← mul_assoc] at hx
    exact hx
  refine isBigO_of_boundary_add_integral (C := C) (c := 2 / Real.log 2)
    (H := fun t ↦ (θ t - t) / (t * Real.log t ^ 2)) (B := fun x ↦ (θ x - x) / Real.log x)
    (b := 2) hw hw₁ ((eventually_gt_atTop (1 : ℝ)).mono fun _ hx ↦
      primeCounting_sub_logIntegral_eq hx) ?_ ?_
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    rw [Real.norm_eq_abs]
    exact (theta_error_abel_bounds h₁ hx).1
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    rw [Real.norm_eq_abs]
    exact (theta_error_abel_bounds h₁ hx).2

/-- Conversely, an upper bound on the absolute prime-counting error gives the
corresponding bound on the error in `θ` with one more logarithm. -/
theorem theta_sub_self_isBigO_of_primeCounting_sub_logIntegral {g : ℝ → ℝ}
    (hg : ∀ᶠ t in atTop, ∀ x ≥ t, g t ≤ g x)
    (hg₁ : ∀ᶠ t in atTop, 0 < g t)
    (h : (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] g) :
    (fun x ↦ θ x - x) =O[atTop] (fun x ↦ g x * Real.log x) := by
  obtain ⟨C, -, hb⟩ := isBigO_iff'.mp h
  have hd : ∀ᶠ x in atTop, |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ C * g x := by
    filter_upwards [hb, hg₁] with x hx hgx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgx] at hx
  refine isBigO_of_boundary_add_integral (C := C) (c := -2)
    (B := fun x ↦ ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x)
    (H := fun t ↦ -(((π ⌊t⌋₊ : ℝ) - logIntegral t) / t))
    (b := 2) hg hg₁ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [intervalIntegral.integral_neg,
      theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral hx]
    ring
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right hx hl.le
  · filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with x hx h₀
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos h₀]
    exact div_le_div_of_nonneg_right hx h₀.le

/-- Equivalence of the two classical prime error bounds in the von Koch criterion. -/
theorem psi_sub_self_isBigO_iff_primeCounting_sub_logIntegral :
    (fun x ↦ ψ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) ↔
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) := by
  have hs : Real.sqrt =O[atTop] fun x ↦ √x * Real.log x ^ 2 := by
    simpa using (isBigO_refl Real.sqrt atTop).mul
      ((Real.isLittleO_const_log_atTop (c := 1)).isBigO.pow 2)
  rw [psi_sub_self_isBigO_iff_theta_sub_self hs]
  have hw : ∀ᶠ t in atTop, ∀ x ≥ t, √t ≤ √x :=
    Eventually.of_forall fun _ _ h ↦ Real.sqrt_le_sqrt h
  have hw₁ : ∀ᶠ t in atTop, 0 < √t :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ Real.sqrt_pos_of_pos h
  refine ⟨primeCounting_sub_logIntegral_isBigO_of_theta_sub_self hw hw₁, fun h ↦ ?_⟩
  simp only [pow_two, ← mul_assoc]
  refine theta_sub_self_isBigO_of_primeCounting_sub_logIntegral ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    intro x hx
    exact mul_le_mul (Real.sqrt_le_sqrt hx) (Real.log_le_log (zero_lt_one.trans ht) hx)
      (Real.log_nonneg ht.le) (Real.sqrt_nonneg x)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hx)) (Real.log_pos hx)

end Chebyshev
