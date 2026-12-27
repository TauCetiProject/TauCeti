/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
public import TauCeti.NumberTheory.Chebyshev.PsiSubTheta
import TauCeti.NumberTheory.Chebyshev.Integrability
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

open TauCeti.Real (logIntegral li li_eq_logIntegral_add_li_two intervalIntegrable_logIntegral_div
  integral_logIntegral_div)

/-- Partial summation for the error in `θ`, with the lower endpoint term for `Li(2) = 0`. -/
theorem theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral {x : ℝ}
    (hx : 2 ≤ x) :
    θ x - x = ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x -
      (∫ t in 2..x, ((π ⌊t⌋₊ : ℝ) - logIntegral t) / t) - 2 := by
  simp only [sub_div]
  rw [intervalIntegral.integral_sub (intervalIntegrable_primeCounting_div 2 x)
    (intervalIntegrable_logIntegral_div one_lt_two (one_lt_two.trans_le hx)),
    integral_logIntegral_div (one_lt_two.trans_le hx),
    theta_eq_primeCounting_mul_log_sub_integral hx]
  ring

/-- A uniform error for `θ` over a finite interval gives a bound at the right endpoint.
The additive constant comes from the normalization of `Li` at two. -/
theorem abs_primeCounting_sub_logIntegral_le_of_abs_theta_sub_self_le {x M : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |θ t - t| ≤ M * Real.log t ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ 2 * M * Real.log x + 2 / Real.log 2 := by
  have hx₁ := one_lt_two.trans_le hx
  have hb : |(θ x - x) / Real.log x| ≤ M * Real.log x := by
    have hl := Real.log_pos hx₁
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_assoc, ← pow_two]
    exact h x ⟨hx, le_rfl⟩
  have hi : |∫ t in 2..x, (θ t - t) / (t * Real.log t ^ 2)| ≤ M * Real.log x := by
    refine abs_integral_le_mul_log one_lt_two.le hx fun t ht ↦ ?_
    have ht₀ := two_pos.trans_le ht.1
    have hl := Real.log_pos (one_lt_two.trans_le ht.1)
    rw [abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ ht₀.ne']
    exact h t ht
  rw [primeCounting_sub_logIntegral_eq hx₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (div_pos two_pos (Real.log_pos one_lt_two)), two_mul, add_mul]
  exact add_le_add_left ((abs_add_le _ _).trans (add_le_add hb hi)) _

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
    refine (abs_theta_sub_self_le_of_abs_psi_sub_self_le hσ ht.1 (h t ht)).trans ?_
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
    have hl := Real.log_pos h₁
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_assoc (C * w x), ← pow_two]
    exact hx
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    have hx₀ := zero_lt_one.trans h₁
    rw [abs_div, abs_of_pos (show 0 < x * Real.log x ^ 2 by positivity)]
    rw [div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ hx₀.ne']
    exact hx

/-- Conversely, an upper bound on the absolute prime-counting error gives the
corresponding bound on the error in `θ` with one more logarithm. -/
theorem theta_sub_self_isBigO_of_primeCounting_sub_logIntegral {w : ℝ → ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (h : (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x ↦ w x * Real.log x)) :
    (fun x ↦ θ x - x) =O[atTop] (fun x ↦ w x * Real.log x ^ 2) := by
  obtain ⟨C, -, hb⟩ := isBigO_iff'.mp h
  have hd : ∀ᶠ x in atTop, |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ C * (w x * Real.log x) := by
    filter_upwards [hb, hw₁, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hwx hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ w x * Real.log x by positivity)] at hx
    exact hx
  simp only [pow_two, ← mul_assoc]
  refine isBigO_of_boundary_add_integral (C := C) (c := -2)
    (w := fun x ↦ w x * Real.log x)
    (B := fun x ↦ ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x)
    (H := fun t ↦ -(((π ⌊t⌋₊ : ℝ) - logIntegral t) / t))
    (b := 2) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hw, hw₁, eventually_gt_atTop (1 : ℝ)] with t ht hwₜ ht₁
    intro x hx
    exact mul_le_mul (ht x hx) (Real.log_le_log (zero_lt_one.trans ht₁) hx)
      (Real.log_nonneg ht₁.le) (hwₜ.le.trans (ht x hx))
  · filter_upwards [hw₁, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    exact mul_pos hx (zero_lt_one.trans_le hl)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [intervalIntegral.integral_neg,
      theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral hx]
    ring
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right hx hl.le
  · filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with x hx h₀
    rw [abs_neg, abs_div, abs_of_pos h₀]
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
  exact ⟨primeCounting_sub_logIntegral_isBigO_of_theta_sub_self hw hw₁,
    theta_sub_self_isBigO_of_primeCounting_sub_logIntegral hw hw₁⟩

/-- Changing from `Li` to `li` preserves any error bound that absorbs constants. -/
theorem primeCounting_sub_logIntegral_isBigO_iff_sub_li {g : ℝ → ℝ}
    (hg : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] g) :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] g ↔
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - li x) =O[atTop] g := by
  apply IsBigO.congr_of_sub
  refine ((isBigO_const_const (li 2) one_ne_zero atTop).trans hg).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [li_eq_logIntegral_add_li_two hx, sub_sub_sub_cancel_left, add_sub_cancel_left]

end Chebyshev
