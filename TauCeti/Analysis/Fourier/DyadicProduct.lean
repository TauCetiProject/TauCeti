/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Analysis.Fourier.Monomial

/-!
# Dyadic products of the Fourier character

Doubling the argument squares the Fourier character `𝐞 t = e^{2πit}`, so the products of
`1 + e^{-2πiξ/2ᵏ}` over the dyadic scales `1 ≤ k ≤ J` telescope. This is the complex form of
Viète's product for the sine, and it bounds the averages `(1 + e^{-2πiξ/2ᵏ}) / 2`, whose product
is `O(1 / |ξ|)`.

## Main results

* `Real.norm_one_add_fourierChar`: `|1 + e^{2πit}| = 2 |cos (πt)|`.
* `Real.prod_one_add_fourierChar_mul_one_sub`: the telescoping identity
  `(∏_{1 ≤ k ≤ J} (1 + e^{-2πiξ/2ᵏ})) · (1 - e^{-2πiξ/2ᴶ}) = 1 - e^{-2πiξ}`.
* `Real.norm_prod_one_add_fourierChar_div_two_mul_le`: the product of the averages
  `(1 + e^{-2πiξ/2ᵏ}) / 2` over `1 ≤ k ≤ J` is at most `1 / |2ξ|` when `|2ξ| ≤ 2ᴶ`.
-/

public section

open Finset
open scoped FourierTransform

namespace Real

/-- The modulus of `1 + e^{2πit}` is `2 |cos (πt)|`. -/
theorem norm_one_add_fourierChar (t : ℝ) : ‖1 + (𝐞 t : ℂ)‖ = 2 * |cos (π * t)| := by
  have h : 1 + (𝐞 t : ℂ) = 2 * Complex.cos ((π * t : ℝ) : ℂ) * Complex.exp ((π * t : ℝ) * .I) := by
    rw [fourierChar_apply, Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add,
      add_comm (1 : ℂ), ← Complex.exp_zero]
    congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_two,
    ← Complex.ofReal_cos, Complex.norm_real, norm_eq_abs]

/-- The telescoping identity
`(∏_{1 ≤ k ≤ J} (1 + e^{-2πiξ/2ᵏ})) · (1 - e^{-2πiξ/2ᴶ}) = 1 - e^{-2πiξ}`. -/
theorem prod_one_add_fourierChar_mul_one_sub (J : ℕ) (ξ : ℝ) :
    (∏ k ∈ range J, (1 + (𝐞 (-(ξ / 2 ^ (k + 1))) : ℂ))) * (1 - 𝐞 (-(ξ / 2 ^ J))) =
      1 - 𝐞 (-ξ) := by
  have hpow {i : ℕ} (hi : i ≤ J) :
      (𝐞 (-(ξ / 2 ^ J)) : ℂ) ^ 2 ^ i = 𝐞 (-(ξ / 2 ^ (J - i))) := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← pow_sub_mul_pow 2 hi]
    congr 2
    push_cast
    field_simp
  have h := pow_two_pow_sub_pow_two_pow (x := (1 : ℂ)) (y := 𝐞 (-(ξ / 2 ^ J))) J
  simp only [one_pow] at h
  rw [hpow le_rfl, Nat.sub_self, pow_zero, div_one] at h
  rw [h, ← prod_range_reflect]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [hpow hi'.le, show J - 1 - i + 1 = J - i by omega]

/-- The product `∏_{1 ≤ k ≤ J} (1 + e^{-2πiξ/2ᵏ}) / 2` is at most `1 / |2ξ|` in modulus when
`|2ξ| ≤ 2ᴶ`. -/
theorem norm_prod_one_add_fourierChar_div_two_mul_le {J : ℕ} {ξ : ℝ} (hJ : 2 * |ξ| ≤ 2 ^ J) :
    ‖∏ k ∈ range J, (1 + (𝐞 (-(ξ / 2 ^ (k + 1))) : ℂ)) / 2‖ * (2 * |ξ|) ≤ 1 := by
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hx : |-(ξ / 2 ^ J)| ≤ 1 / 2 := by
    rw [abs_neg, abs_div, abs_of_pos h2J, div_le_iff₀ h2J]
    linarith
  have hlow : 4 * |ξ| / 2 ^ J ≤ ‖1 - (𝐞 (-(ξ / 2 ^ J)) : ℂ)‖ := by
    have h := TauCeti.four_mul_abs_le_norm_exp_two_pi_I_mul_sub_one hx
    rw [abs_neg, abs_div, abs_of_pos h2J, ← mul_div_assoc] at h
    rw [norm_sub_rev, fourierChar_apply]
    convert h using 4
    push_cast
    ring
  have htel := congrArg (‖·‖) (prod_one_add_fourierChar_mul_one_sub J ξ)
  have hup : ‖1 - (𝐞 (-ξ) : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
  rw [norm_mul] at htel
  have hP := (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans (htel.trans_le hup)
  rw [prod_div_distrib, prod_const, card_range, norm_div, norm_pow, Complex.norm_two,
    div_mul_eq_mul_div, div_le_one h2J]
  rw [← mul_div_assoc, div_le_iff₀ h2J] at hP
  linarith

end Real
