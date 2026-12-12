/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Binomial

/-!
# Elementary closed forms of the regularized Gauss hypergeometric function

On the open unit disc, the equal-parameter identity (DLMF 15.4.6) is
`𝐅(a, b; b; z) = (1 - z) ^ (-a) / Γ(b)` for all complex parameters `a` and `b`, including
nonpositive integers `b`, where both sides vanish. It follows directly from the binomial series.

The Gauss functions `F(a, a + 1/2; 1/2; z²)` and `F(a, a + 1/2; 3/2; z²)`
are the even and odd parts of the binomial series of `(1 + z)^{-2a}` and `(1 + z)^{1 - 2a}`
(DLMF 15.4.7 and 15.4.9):

* `F(a, a + 1/2; 1/2; z²) = ((1 + z)^{-2a} + (1 - z)^{-2a}) / 2`;
* `2 (1 - 2a) z F(a, a + 1/2; 3/2; z²) = (1 + z)^{1 - 2a} - (1 - z)^{1 - 2a}`.

They are stated for Mathlib's regularized function `𝐅 = F / Γ(c)`, with `Γ(1/2) = √π` and
`Γ(3/2) = Γ(1/2)/2`, and hold for every complex `a` and every `z` with `‖z‖ < 1`. The second is
stated multiplied out, so it also holds at `z = 0` and `a = 1/2`.

Both are proved by comparing coefficients: the coefficients of `𝐅(a, a + 1/2; c; ·)` and the
even-, respectively odd-indexed, binomial coefficients satisfy the same first-order recurrence.
With Pfaff's transformation they evaluate the Jacobi functions `φ_λ^{(α,β)}` with
`(α, β) = (-1/2, -1/2)`, `(1/2, -1/2)` and `(1/2, 1/2)` in elementary terms.

## Main results

* `Complex.regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma`:
  `𝐅(a, b; b; z) = (1 - z) ^ (-a) / Γ(b)` (DLMF 15.4.6).
* `Complex.Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq`:
  `Γ(1/2) 𝐅(a, a + 1/2; 1/2; z²) = ((1 + z)^{-2a} + (1 - z)^{-2a}) / 2`.
* `Complex.Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq`:
  `Γ(1/2) ((1 - 2a) z) 𝐅(a, a + 1/2; 3/2; z²) = (1 + z)^{1 - 2a} - (1 - z)^{1 - 2a}`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.4.6, 15.4.7 and 15.4.9.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, §2.1, p. 64.
-/

public section

namespace Complex

/-- **DLMF 15.4.6** on the open unit disk, in regularized form, for all parameters:
`𝐅(a, b; b; z) = (1 - z) ^ (-a) / Γ(b)`. At a nonpositive integer `b` both sides vanish. -/
theorem regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma (a b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b b z = (1 - z) ^ (-a) / Gamma b := by
  refine (hasSum_regularizedGaussHGFun a b b hz).unique ?_
  have h := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hz).div_const
    (Gamma b)
  rw [one_div, ← cpow_neg] at h
  convert h using 1
  funext n
  rw [coeff_regularizedGaussHGFunSeries,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    div_eq_mul_inv _ (Gamma b), inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast b n]
  ring

/-- The leading factor `(k + 1)(c + k)` of the Gauss coefficient recurrence is nonzero when
`0 < re c`. -/
private theorem add_one_mul_add_natCast_ne_zero {c : ℂ} (hc : 0 < c.re) (k : ℕ) :
    ((k : ℂ) + 1) * (c + k) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast k.succ_ne_zero) fun h => ?_
  have := congrArg re h
  simp only [add_re, natCast_re, zero_re] at this
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- The even-indexed binomial coefficients of `(1 + y)^{-2a}` are the coefficients of
`Γ(1/2) 𝐅(a, a + 1/2; 1/2; ·)`. -/
private theorem choose_neg_two_mul_two_mul (a : ℂ) (k : ℕ) :
    Ring.choose (-2 * a) (2 * k) =
      Gamma (1 / 2) * (regularizedGaussHGFunSeries a (a + 1 / 2) (1 / 2)).coeff k := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  induction k with
  | zero =>
    rw [mul_zero, Ring.choose_zero_right, coeff_regularizedGaussHGFunSeries_zero,
      mul_inv_cancel₀ hΓ]
  | succ k ih =>
    have hrec := add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one a (a + 1 / 2)
      (1 / 2) k
    have h₁ := Ring.choose_smul_choose (-2 * a) (n := 2 * k + 1) (k := 2 * k)
      (Nat.le_succ _)
    have h₂ := Ring.choose_smul_choose (-2 * a) (n := 2 * k + 1 + 1) (k := 2 * k + 1)
      (Nat.le_succ _)
    have hk := add_one_mul_add_natCast_ne_zero (c := 1 / 2) (by norm_num) k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    simp only [Nat.choose_succ_self_right, Ring.choose_one_right, Nat.add_sub_cancel_left,
      nsmul_eq_mul] at h₁ h₂
    push_cast at hrec h₁ h₂ ⊢
    refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) (mul_ne_zero (two_ne_zero' ℂ) hk)) ?_
    -- Two steps of the binomial recurrence against one step of the Gauss recurrence.
    linear_combination (2 * (k : ℂ) + 1) * h₂ + (-2 * a - 2 * k - 1) * h₁ -
      4 * Gamma (1 / 2) * hrec + 4 * (a + k) * (a + 1 / 2 + k) * ih

/-- **DLMF 15.4.7** on the open unit disc, in regularized form:
`Γ(1/2) 𝐅(a, a + 1/2; 1/2; z²) = ((1 + z)^{-2a} + (1 - z)^{-2a}) / 2`. -/
theorem Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq (a : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Gamma (1 / 2) * regularizedGaussHGFun a (a + 1 / 2) (1 / 2) (z ^ 2) =
      ((1 + z) ^ (-2 * a) + (1 - z) ^ (-2 * a)) / 2 := by
  have hz2 : ‖z ^ 2‖ < 1 := (norm_pow z 2).trans_lt (pow_lt_one₀ (norm_nonneg z) hz two_ne_zero)
  -- The binomial series of `(1 + z)^{-2a} + (1 - z)^{-2a}` has only even terms.
  have hsum := (hasSum_ringChoose_mul_pow (-2 * a) hz).add
    (hasSum_ringChoose_mul_pow (-2 * a) (z := -z) (by rwa [norm_neg]))
  rw [← sub_eq_add_neg] at hsum
  have hodd : ∀ n ∉ Set.range (fun k : ℕ => 2 * k),
      Ring.choose (-2 * a) n * z ^ n + Ring.choose (-2 * a) n * (-z) ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : Odd n := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ => hn ⟨k, by dsimp only; omega⟩
    rw [Odd.neg_pow ⟨k, rfl⟩]
    ring
  have heven := ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff hodd).mpr hsum
  refine HasSum.unique ?_ (heven.div_const 2)
  convert (hasSum_regularizedGaussHGFun a (a + 1 / 2) (1 / 2) hz2).mul_left (Gamma (1 / 2))
    using 1
  funext k
  simp only [Function.comp_apply, choose_neg_two_mul_two_mul, Even.neg_pow ⟨k, two_mul k⟩,
    pow_mul]
  ring

/-- The odd-indexed binomial coefficients of `(1 + y)^{1 - 2a}` are the coefficients of
`Γ(1/2) (1 - 2a)/2 𝐅(a, a + 1/2; 3/2; ·)`. -/
private theorem two_mul_choose_one_sub_two_mul_two_mul_add_one (a : ℂ) (k : ℕ) :
    2 * Ring.choose (1 - 2 * a) (2 * k + 1) =
      Gamma (1 / 2) * (1 - 2 * a) *
        (regularizedGaussHGFunSeries a (a + 1 / 2) (3 / 2)).coeff k := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, Ring.choose_one_right, coeff_regularizedGaussHGFunSeries_zero,
      Gamma_three_halves_eq_Gamma_one_half_div_two]
    field_simp
  | succ k ih =>
    have hrec := add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one a (a + 1 / 2)
      (3 / 2) k
    have h₁ := Ring.choose_smul_choose (1 - 2 * a) (n := 2 * k + 1 + 1) (k := 2 * k + 1)
      (Nat.le_succ _)
    have h₂ := Ring.choose_smul_choose (1 - 2 * a) (n := 2 * k + 2 + 1) (k := 2 * k + 2)
      (Nat.le_succ _)
    have hk := add_one_mul_add_natCast_ne_zero (c := 3 / 2) (by norm_num) k
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
    simp only [Nat.choose_succ_self_right, Ring.choose_one_right, Nat.add_sub_cancel_left,
      nsmul_eq_mul] at h₁ h₂
    push_cast at hrec h₁ h₂ ⊢
    refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) (mul_ne_zero (two_ne_zero' ℂ) hk)) ?_
    -- Two steps of the binomial recurrence against one step of the Gauss recurrence.
    linear_combination 2 * ((2 * (k : ℂ) + 2) * h₂ + (1 - 2 * a - 2 * k - 2) * h₁) -
      4 * Gamma (1 / 2) * (1 - 2 * a) * hrec + 4 * (a + k) * (a + 1 / 2 + k) * ih

/-- **DLMF 15.4.9** on the open unit disc, in regularized and multiplied-out form:
`Γ(1/2) ((1 - 2a) z) 𝐅(a, a + 1/2; 3/2; z²) = (1 + z)^{1 - 2a} - (1 - z)^{1 - 2a}`. -/
theorem Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq (a : ℂ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Gamma (1 / 2) * ((1 - 2 * a) * z) * regularizedGaussHGFun a (a + 1 / 2) (3 / 2) (z ^ 2) =
      (1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) := by
  have hz2 : ‖z ^ 2‖ < 1 := (norm_pow z 2).trans_lt (pow_lt_one₀ (norm_nonneg z) hz two_ne_zero)
  -- The binomial series of `(1 + z)^{1 - 2a} - (1 - z)^{1 - 2a}` has only odd terms.
  have hsum := (hasSum_ringChoose_mul_pow (1 - 2 * a) hz).sub
    (hasSum_ringChoose_mul_pow (1 - 2 * a) (z := -z) (by rwa [norm_neg]))
  rw [← sub_eq_add_neg] at hsum
  have heven : ∀ n ∉ Set.range (fun k : ℕ => 2 * k + 1),
      Ring.choose (1 - 2 * a) n * z ^ n - Ring.choose (1 - 2 * a) n * (-z) ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : Even n := Nat.not_odd_iff_even.mp fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    rw [Even.neg_pow ⟨k, rfl⟩]
    ring
  have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun i j h => by
    simpa using h
  have hodd := (hinj.hasSum_iff heven).mpr hsum
  refine HasSum.unique ?_ hodd
  convert ((hasSum_regularizedGaussHGFun a (a + 1 / 2) (3 / 2) hz2).mul_left
    (Gamma (1 / 2) * ((1 - 2 * a) * z))) using 1
  funext k
  have hc := two_mul_choose_one_sub_two_mul_two_mul_add_one a k
  simp only [Function.comp_apply, Odd.neg_pow ⟨k, rfl⟩, pow_succ, pow_mul]
  linear_combination z * (z ^ 2) ^ k * hc

end Complex
