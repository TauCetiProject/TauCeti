/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SecondTransformation

/-!
# `Bi` and `Bi′` through Kummer's function

With `ζ = (2/3) z^{3/2}` (principal power), `₁F₁(a; b; x) = Γ(b) 𝐌(a, b, x)` for Olver's
regularized Kummer function `𝐌(a, b, x) = Complex.regularizedHGFun {a} {b} x`, and with `ζ^{2/3}`,
`ζ^{4/3}` read as `(2/3)^{2/3} z` and `(2/3)^{4/3} z²`, DLMF 9.6.25–9.6.26 state, for every
complex `z`,

`Bi(z) = e^{−ζ} ₁F₁(1/6; 1/3; 2ζ) / (3^{1/6} Γ(⅔))
  + 3^{5/6} ζ^{2/3} e^{−ζ} ₁F₁(5/6; 5/3; 2ζ) / (2^{2/3} Γ(⅓))`,

`Bi′(z) = 3^{1/6} e^{−ζ} ₁F₁(−1/6; −1/3; 2ζ) / Γ(⅓)
  + 3^{7/6} ζ^{4/3} e^{−ζ} ₁F₁(7/6; 7/3; 2ζ) / (2^{7/3} Γ(⅔))`.

Kummer's second transformation `e^{−x} 𝐌(a, 2a, 2x) = Γ(a + ½) Γ(2a)⁻¹ 𝐅(a + ½, x²/4)`
(`Complex.exp_neg_mul_kummer_two_mul`), applied at `x = ζ`, where `ζ²/4 = z³/9` for every `z`,
turns each term into the corresponding term of the Maclaurin series of `Bi` and `Bi′` through the
regularized `₀F₁` (`TauCeti.airyBi_def`, `TauCeti.deriv_airyBi`).

## Main results

* `TauCeti.airyBi_eq_kummer`: DLMF 9.6.25.
* `TauCeti.deriv_airyBi_eq_kummer`: DLMF 9.6.26.

## References

* F. W. J. Olver, Chapter 9 of the NIST Digital Library of Mathematical Functions, Release 1.2.8
  of 2026-09-15, 9.6.25–9.6.26, <https://dlmf.nist.gov/9.6.E25>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/Relations/InverseBesselRelations.lean` (`airyBi_eq_kummerM`,
`airyBiDeriv_eq_kummerM`), stated there for `z ≠ 0` with `ζ^{2/3}` through a logarithm.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- Kummer's second transformation at `x = ζ = (2/3) z^{3/2}`, where `ζ²/4 = z³/9`. -/
private theorem exp_neg_mul_kummer_airyZeta {a b c : ℂ} (hb : 2 * a = b) (hc : a + 1 / 2 = c)
    (hc' : ∀ k : ℕ, c ≠ -k) (z : ℂ) :
    cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
        regularizedHGFun {a} {b} (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) =
      Gamma c / Gamma b * regularizedHGFun 0 {c} (z ^ 3 / 9) := by
  subst hb hc
  have hz3 : (z ^ (3 / 2 : ℂ)) ^ 2 = z ^ 3 := by
    rw [← cpow_nat_mul]
    norm_num
  rw [exp_neg_mul_kummer_two_mul hc', mul_pow, hz3]
  ring_nf

/-- `(2/3)^r = 2^r / 3^r` for the principal power. -/
private theorem two_div_three_cpow (r : ℂ) : (2 / 3 : ℂ) ^ r = (2 : ℂ) ^ r / (3 : ℂ) ^ r := by
  have h := div_cpow_ofReal_nonneg (a := 2) (b := 3) (by norm_num) (by norm_num) r
  push_cast at h
  exact h

/-- **DLMF 9.6.25**: `Bi` through Kummer's function, with `ζ = (2/3) z^{3/2}`,
`₁F₁(a; b; x) = Γ(b) 𝐌(a, b, x)` and `ζ^{2/3}` read as `(2/3)^{2/3} z`, for every complex `z`. -/
theorem airyBi_eq_kummer (z : ℂ) :
    airyBi z =
      cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
          (Gamma (1 / 3) * regularizedHGFun {1 / 6} {1 / 3} (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))) /
          ((3 : ℂ) ^ (1 / 6 : ℂ) * Gamma (2 / 3)) +
        (3 : ℂ) ^ (5 / 6 : ℂ) * ((2 / 3 : ℂ) ^ (2 / 3 : ℂ) * z) *
            cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
          (Gamma (5 / 3) * regularizedHGFun {5 / 6} {5 / 3} (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))) /
          ((2 : ℂ) ^ (2 / 3 : ℂ) * Gamma (1 / 3)) := by
  have E1 := exp_neg_mul_kummer_airyZeta (a := 1 / 6) (b := 1 / 3) (c := 2 / 3) (by norm_num)
    (by norm_num) (ne_neg_natCast_of_re_pos (by norm_num)) z
  have E2 := exp_neg_mul_kummer_airyZeta (a := 5 / 6) (b := 5 / 3) (c := 4 / 3) (by norm_num)
    (by norm_num) (ne_neg_natCast_of_re_pos (by norm_num)) z
  have hΓ1 : Gamma (1 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓ2 : Gamma (2 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓ5 : Gamma (5 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓ4 : Gamma (4 / 3) = 1 / 3 * Gamma (1 / 3) := by
    rw [← Gamma_add_one _ (by norm_num)]
    norm_num
  have c1 : Gamma (1 / 3) / ((3 : ℂ) ^ (1 / 6 : ℂ) * Gamma (2 / 3)) *
      (Gamma (2 / 3) / Gamma (1 / 3)) = (3 : ℂ) ^ (-1 / 6 : ℂ) := by
    rw [neg_div, cpow_neg]
    field_simp
  have c2 : (3 : ℂ) ^ (5 / 6 : ℂ) * (2 / 3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (5 / 3) /
      ((2 : ℂ) ^ (2 / 3 : ℂ) * Gamma (1 / 3)) * (Gamma (4 / 3) / Gamma (5 / 3)) =
      (3 : ℂ) ^ (-5 / 6 : ℂ) := by
    have h3 : (3 : ℂ) ^ (5 / 6 : ℂ) = 3 ^ (-5 / 6 : ℂ) * 3 ^ (2 / 3 : ℂ) * 3 := by
      rw [← cpow_add _ _ three_ne_zero, ← cpow_add_one_of_ne_zero three_ne_zero]
      norm_num
    rw [two_div_three_cpow, h3, hΓ4]
    field_simp
  rw [airyBi_def]
  linear_combination (-(Gamma (1 / 3) / ((3 : ℂ) ^ (1 / 6 : ℂ) * Gamma (2 / 3)))) * E1 -
      (3 : ℂ) ^ (5 / 6 : ℂ) * ((2 / 3 : ℂ) ^ (2 / 3 : ℂ) * z) * Gamma (5 / 3) /
        ((2 : ℂ) ^ (2 / 3 : ℂ) * Gamma (1 / 3)) * E2 -
    regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * c1 -
    z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * c2

/-- **DLMF 9.6.26**: `Bi′` through Kummer's function, with `ζ = (2/3) z^{3/2}`,
`₁F₁(a; b; x) = Γ(b) 𝐌(a, b, x)` and `ζ^{4/3}` read as `(2/3)^{4/3} z²`, for every complex `z`. -/
theorem deriv_airyBi_eq_kummer (z : ℂ) :
    deriv airyBi z =
      (3 : ℂ) ^ (1 / 6 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
          (Gamma (-1 / 3) *
            regularizedHGFun {-1 / 6} {-1 / 3} (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))) /
          Gamma (1 / 3) +
        (3 : ℂ) ^ (7 / 6 : ℂ) * ((2 / 3 : ℂ) ^ (4 / 3 : ℂ) * z ^ 2) *
            cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
          (Gamma (7 / 3) * regularizedHGFun {7 / 6} {7 / 3} (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))) /
          ((2 : ℂ) ^ (7 / 3 : ℂ) * Gamma (2 / 3)) := by
  have E1 := exp_neg_mul_kummer_airyZeta (a := -1 / 6) (b := -1 / 3) (c := 1 / 3) (by norm_num)
    (by norm_num) (ne_neg_natCast_of_re_pos (by norm_num)) z
  have E2 := exp_neg_mul_kummer_airyZeta (a := 7 / 6) (b := 7 / 3) (c := 5 / 3) (by norm_num)
    (by norm_num) (ne_neg_natCast_of_re_pos (by norm_num)) z
  have hΓ1 : Gamma (1 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓ2 : Gamma (2 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓ7 : Gamma (7 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hΓm : Gamma (-1 / 3) ≠ 0 := fun h => hΓ2 (by
    rw [show (2 / 3 : ℂ) = -1 / 3 + 1 by norm_num, Gamma_add_one _ (by norm_num), h, mul_zero])
  have hΓ5 : Gamma (5 / 3) = 2 / 3 * Gamma (2 / 3) := by
    rw [← Gamma_add_one _ (by norm_num)]
    norm_num
  have c1 : (3 : ℂ) ^ (1 / 6 : ℂ) * Gamma (-1 / 3) / Gamma (1 / 3) *
      (Gamma (1 / 3) / Gamma (-1 / 3)) = (3 : ℂ) ^ (1 / 6 : ℂ) := by
    rw [mul_div_assoc, mul_assoc, div_mul_div_comm, mul_comm (Gamma (1 / 3)),
      div_self (mul_ne_zero hΓm hΓ1), mul_one]
  have c2 : (3 : ℂ) ^ (7 / 6 : ℂ) * (2 / 3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (7 / 3) /
      ((2 : ℂ) ^ (7 / 3 : ℂ) * Gamma (2 / 3)) * (Gamma (5 / 3) / Gamma (7 / 3)) =
      (3 : ℂ) ^ (-1 / 6 : ℂ) / 3 := by
    have h3 : (3 : ℂ) ^ (7 / 6 : ℂ) = 3 ^ (-1 / 6 : ℂ) * 3 ^ (4 / 3 : ℂ) := by
      rw [← cpow_add _ _ three_ne_zero]
      norm_num
    have h2 : (2 : ℂ) ^ (7 / 3 : ℂ) = 2 ^ (4 / 3 : ℂ) * 2 := by
      rw [← cpow_add_one_of_ne_zero two_ne_zero]
      norm_num
    rw [two_div_three_cpow, h3, h2, hΓ5]
    field_simp
  rw [deriv_airyBi]
  linear_combination (-((3 : ℂ) ^ (1 / 6 : ℂ) * Gamma (-1 / 3) / Gamma (1 / 3))) * E1 -
      (3 : ℂ) ^ (7 / 6 : ℂ) * ((2 / 3 : ℂ) ^ (4 / 3 : ℂ) * z ^ 2) * Gamma (7 / 3) /
        ((2 : ℂ) ^ (7 / 3 : ℂ) * Gamma (2 / 3)) * E2 -
    regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9) * c1 -
    z ^ 2 * regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9) * c2

end TauCeti
