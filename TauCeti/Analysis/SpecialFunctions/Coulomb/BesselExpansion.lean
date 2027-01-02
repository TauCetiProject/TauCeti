/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Buchholz

/-!
# Expansions of the regular Coulomb wave in Bessel functions

With `t = 2|η|ρ`, the regular Coulomb wave `F_ℓ(η, ρ)` has expansions in the modified Bessel
functions `I_k(2√t)` for `η > 0` (DLMF 33.9.3) and in the Bessel functions `J_k(2√t)` for `η < 0`
(DLMF 33.9.4), with coefficients `b_k`, `k ≥ 2ℓ + 1`, given by `b_{2ℓ} = 0`, `b_{2ℓ+1} = 1`,
`b_{2ℓ+2} = 0` and `4η²(k − 2ℓ) b_{k+1} + k b_{k−1} + b_{k−2} = 0` for `k ≥ 2ℓ + 2`
(DLMF 33.9.5). DLMF prints 33.9.4 without the sign `(−1)^{k+1}` of its `k`-th term; without that
sign the sum is not `F_ℓ`.

Both expansions are Buchholz's expansion `Complex.hasSum_regularizedHGFun_buchholz` of the Kummer
function in `F_ℓ(η, z) = C_ℓ(η) z^{ℓ+1} e^{iz} (2ℓ + 1)! 𝐌(ℓ + 1 + iη, 2ℓ + 2, −2iz)`: there the
factor `e^{−iz}` of the expansion cancels `e^{iz}`, the argument of the regularized `₀F₁` is
`2ηz`, and the coefficients `Aₛ` of Buchholz's expansion are `Aₛ = iˢ (2η)ˢ b_{2ℓ+1+s}`. This gives
the expansion `TauCeti.hasSum_coulombFComplex_buchholz` in the functions
`(2ηz)ʲ 𝐅(2ℓ + 2 + j, 2ηz)` at every complex `z`; at real `ρ ≥ 0` these are the Bessel terms.

## Main definitions

* `TauCeti.coulombBesselCoeff ℓ η j`: the coefficient `b_{2ℓ+1+j}` (DLMF 33.9.5), with the junk
  values of division by zero at `η = 0`.

## Main results

* `TauCeti.coulombBesselCoeff_zero`, `TauCeti.coulombBesselCoeff_one`,
  `TauCeti.coulombBesselCoeff_two`, `TauCeti.coulombBesselCoeff_add_three`,
  `TauCeti.coulombBesselCoeff_recurrence`: the initial values and the recurrence DLMF 33.9.5.
* `TauCeti.buchholzCoeff_eq_coulombBesselCoeff`: the coefficients of Buchholz's expansion at
  `a = ℓ + 1 + iη`, `b = 2ℓ + 2` are `iʲ (2η)ʲ b_{2ℓ+1+j}`, for `η ≠ 0`.
* `TauCeti.hasSum_coulombFComplex_buchholz`: for `η ≠ 0` and every complex `z`,
  `F_ℓ(η, z) = C_ℓ(η) (2ℓ + 1)! z^{ℓ+1} ∑ⱼ b_{2ℓ+1+j} (2ηz)ʲ 𝐅(2ℓ + 2 + j, 2ηz)`.
* `TauCeti.hasSum_coulombF_besselI`: the expansion in `I_k(2√t)` for `η > 0`, `ρ ≥ 0`
  (DLMF 33.9.3).
* `TauCeti.hasSum_coulombF_besselJ`: the expansion in `J_k(2√t)` for `η < 0`, `ρ ≥ 0`
  (DLMF 33.9.4 with the sign `(−1)^{k+1}`).

## References

* I. J. Thompson, Chapter 33 of the NIST Digital Library of Mathematical Functions, 33.9.3–33.9.5,
  <https://dlmf.nist.gov/33.9>; F. W. J. Olver, D. W. Lozier, R. F. Boisvert and C. W. Clark
  (eds.), *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, p. 746.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Coulomb/RhoEtaSeries/BesselExpansions.lean` (`besselSeriesCoeffB_initial`,
`besselSeriesCoeffB_recurrence`, `coulombF_eq_besselI_series`, `coulombF_eq_besselJ_series`). The
proofs there go through the power series of `F_ℓ`; the proofs here go through Buchholz's
expansion instead.
-/

public section

noncomputable section

open Complex
open scoped Nat

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficients of the expansions of `F_ℓ` in `I_k` and `J_k` (DLMF 33.9.5), shifted:
`coulombBesselCoeff ℓ η j = b_{2ℓ+1+j}`, where `b_{2ℓ} = 0`, `b_{2ℓ+1} = 1`, `b_{2ℓ+2} = 0` and
`4η²(k − 2ℓ) b_{k+1} + k b_{k−1} + b_{k−2} = 0` for `k ≥ 2ℓ + 2`. At `η = 0` the values from the
third on are the junk values of division by zero. -/
def coulombBesselCoeff (ℓ : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -(2 * (ℓ : ℝ) + 2) / (8 * η ^ 2)
  | m + 3 =>
      -(((2 * ℓ + 3 + m : ℕ) : ℝ) * coulombBesselCoeff ℓ η (m + 1) + coulombBesselCoeff ℓ η m) /
        (4 * η ^ 2 * ((m + 3 : ℕ) : ℝ))

/-- `b_{2ℓ+1} = 1`. -/
@[simp]
theorem coulombBesselCoeff_zero (ℓ : ℕ) (η : ℝ) : coulombBesselCoeff ℓ η 0 = 1 := by
  rw [coulombBesselCoeff]

/-- `b_{2ℓ+2} = 0`. -/
@[simp]
theorem coulombBesselCoeff_one (ℓ : ℕ) (η : ℝ) : coulombBesselCoeff ℓ η 1 = 0 := by
  rw [coulombBesselCoeff]

/-- `b_{2ℓ+3} = −(2ℓ + 2)/(8η²)`. -/
@[simp]
theorem coulombBesselCoeff_two (ℓ : ℕ) (η : ℝ) :
    coulombBesselCoeff ℓ η 2 = -(2 * ℓ + 2) / (8 * η ^ 2) := by
  rw [coulombBesselCoeff]

/-- The recursion of the coefficients, solved for `b_{2ℓ+4+m}`. -/
theorem coulombBesselCoeff_add_three (ℓ : ℕ) (η : ℝ) (m : ℕ) :
    coulombBesselCoeff ℓ η (m + 3) =
      -((2 * ℓ + 3 + m) * coulombBesselCoeff ℓ η (m + 1) + coulombBesselCoeff ℓ η m) /
        (4 * η ^ 2 * (m + 3)) := by
  rw [coulombBesselCoeff]
  push_cast
  ring

/-- **The recurrence of the coefficients** (DLMF 33.9.5 at `k = 2ℓ + 3 + m`): for `η ≠ 0`,
`4η²(m + 3) b_{2ℓ+4+m} + (2ℓ + 3 + m) b_{2ℓ+2+m} + b_{2ℓ+1+m} = 0`. -/
theorem coulombBesselCoeff_recurrence (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (m : ℕ) :
    4 * η ^ 2 * (m + 3) * coulombBesselCoeff ℓ η (m + 3) +
      (2 * ℓ + 3 + m) * coulombBesselCoeff ℓ η (m + 1) + coulombBesselCoeff ℓ η m = 0 := by
  rw [coulombBesselCoeff_add_three, mul_div_cancel₀ _ (by positivity)]
  ring

/-- The coefficients of Buchholz's expansion of `𝐌(ℓ + 1 + iη, 2ℓ + 2, ·)` are
`Aⱼ = iʲ (2η)ʲ b_{2ℓ+1+j}`, for `η ≠ 0`. -/
theorem buchholzCoeff_eq_coulombBesselCoeff (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    ∀ j : ℕ, buchholzCoeff ((ℓ : ℂ) + 1 + η * I) (2 * ℓ + 2) j =
      I ^ j * (2 * η) ^ j * coulombBesselCoeff ℓ η j
  | 0 => by simp
  | 1 => by simp
  | 2 => by
      have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
      rw [buchholzCoeff_two, coulombBesselCoeff_two, mul_pow, I_sq]
      push_cast
      field_simp
      ring
  | m + 3 => by
      have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
      have hm : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 2)
      have hI : I ^ (m + 3) = -(I ^ m * I) := by rw [pow_add, pow_succ I 2, I_sq]; ring
      rw [buchholzCoeff_add_three, coulombBesselCoeff_add_three,
        buchholzCoeff_eq_coulombBesselCoeff ℓ hη (m + 1),
        buchholzCoeff_eq_coulombBesselCoeff ℓ hη m, hI, pow_succ I m]
      push_cast
      field_simp
      ring

/-! ### The expansions -/

/-- **Buchholz's form of the expansions in Bessel functions** (DLMF 33.9.3–33.9.4): for `η ≠ 0`
and every complex `z`,
`F_ℓ(η, z) = C_ℓ(η) (2ℓ + 1)! z^{ℓ+1} ∑ⱼ b_{2ℓ+1+j} (2ηz)ʲ 𝐅(2ℓ + 2 + j, 2ηz)`, where
`𝐅(c, ·)` is the regularized `₀F₁`. -/
theorem hasSum_coulombFComplex_buchholz (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (z : ℂ) :
    HasSum (fun j : ℕ ↦ coulombC ℓ η * ((2 * ℓ + 1)! : ℂ) * z ^ (ℓ + 1) *
        coulombBesselCoeff ℓ η j * (2 * η * z) ^ j *
        regularizedHGFun 0 {2 * (ℓ : ℂ) + 2 + j} (2 * η * z))
      (coulombFComplex ℓ η z) := by
  have h := (hasSum_regularizedHGFun_buchholz ((ℓ : ℂ) + 1 + η * I) (2 * ℓ + 2)
    (-2 * z * I)).mul_left (coulombC ℓ η * z ^ (ℓ + 1) * cexp (z * I) * ((2 * ℓ + 1)! : ℂ))
  rw [show coulombC ℓ η * z ^ (ℓ + 1) * cexp (z * I) * ((2 * ℓ + 1)! : ℂ) *
      regularizedHGFun {(ℓ : ℂ) + 1 + η * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I) =
      coulombFComplex ℓ η z by rw [coulombFComplex_def]; ring] at h
  refine h.congr_fun fun j ↦ ?_
  have harg : -(2 * (ℓ : ℂ) + 2 - 2 * ((ℓ : ℂ) + 1 + η * I)) * (-2 * z * I) / 2 = 2 * η * z := by
    linear_combination (-2 * (η : ℂ) * z) * I_sq
  have hexp : cexp (z * I) * cexp (-2 * z * I / 2) = 1 := by
    rw [← Complex.exp_add, show z * I + -2 * z * I / 2 = 0 by ring, Complex.exp_zero]
  have hpow : (-2 * z * I / 2) ^ j * (I ^ j * (2 * η) ^ j) = (2 * η * z) ^ j := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination (-2 * (η : ℂ) * z) * I_sq
  rw [buchholzCoeff_eq_coulombBesselCoeff ℓ hη, harg]
  linear_combination (-coulombC ℓ η * ((2 * ℓ + 1)! : ℂ) * z ^ (ℓ + 1) *
      coulombBesselCoeff ℓ η j * regularizedHGFun 0 {2 * (ℓ : ℂ) + 2 + j} (2 * η * z)) *
    ((-2 * z * I / 2) ^ j * (I ^ j * (2 * η) ^ j) * hexp + hpow)

/-- For `x ≠ 0` and `s² = xρ`:
`εʲ a x^{−(2ℓ+1)} ρ^{−ℓ} c s^{2ℓ+1+j} s^{2ℓ+1+j} = a ρ^{ℓ+1} c (εxρ)ʲ`. -/
private theorem pow_mul_div_pow_mul_zpow_mul_pow_mul_pow (ℓ j : ℕ) (ε a c : ℝ) {x ρ s : ℝ}
    (hx : x ≠ 0) (hs : s ^ 2 = x * ρ) :
    ε ^ j * a / x ^ (2 * ℓ + 1) * ρ ^ (-(ℓ : ℤ)) * c * s ^ (2 * ℓ + 1 + j) *
        s ^ (2 * ℓ + 1 + j) = a * ρ ^ (ℓ + 1) * c * (ε * x * ρ) ^ j := by
  have hz : ρ ^ (-(ℓ : ℤ)) * ρ ^ (2 * ℓ + 1) = ρ ^ (ℓ + 1) := by
    rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega))), ← zpow_natCast]
    congr 1
    push_cast
    ring
  rw [mul_assoc _ (s ^ _), ← mul_pow, ← sq, hs, ← hz]
  simp only [mul_pow, pow_add _ (2 * ℓ + 1) j]
  field_simp

/-- Normalize the Bessel summand with argument sign `ε` to the Buchholz summand. -/
private theorem coulombBesselSummand_eq_buchholz (ℓ j : ℕ) {η ρ ε x s : ℝ}
    (hx : x ≠ 0) (hs : s ^ 2 = x * ρ) (hε : ε * x = 2 * η) :
    ((ε ^ j * coulombC ℓ η * (2 * ℓ + 1)! / x ^ (2 * ℓ + 1) * ρ ^ (-(ℓ : ℤ)) *
        coulombBesselCoeff ℓ η j * s ^ (2 * ℓ + 1 + j) : ℝ) : ℂ) *
      (((2 * (s : ℂ)) / 2) ^ ((2 * ℓ + 1 + j : ℕ) : ℂ) *
        regularizedHGFun 0 {((2 * ℓ + 1 + j : ℕ) : ℂ) + 1} (ε * ((2 * (s : ℂ)) / 2) ^ 2)) =
      coulombC ℓ η * ((2 * ℓ + 1)! : ℂ) * (ρ : ℂ) ^ (ℓ + 1) *
        coulombBesselCoeff ℓ η j * (2 * η * (ρ : ℂ)) ^ j *
        regularizedHGFun 0 {2 * (ℓ : ℂ) + 2 + j} (2 * η * (ρ : ℂ)) := by
  have key := pow_mul_div_pow_mul_zpow_mul_pow_mul_pow ℓ j ε (coulombC ℓ η * (2 * ℓ + 1)!)
    (coulombBesselCoeff ℓ η j) hx hs
  rw [← mul_assoc (ε ^ j), hε] at key
  have harg : (ε : ℂ) * (s : ℂ) ^ 2 = 2 * η * (ρ : ℂ) := by
    exact_mod_cast show ε * s ^ 2 = 2 * η * ρ by rw [hs, ← mul_assoc, hε]
  have horder : ((2 * ℓ + 1 + j : ℕ) : ℂ) + 1 = 2 * ℓ + 2 + j := by push_cast; ring
  rw [mul_div_cancel_left₀ _ two_ne_zero, cpow_natCast, harg, horder]
  rw [← mul_assoc _ ((s : ℂ) ^ _), ← ofReal_pow s, ← ofReal_mul, key]
  push_cast
  ring

/-- **The expansion in modified Bessel functions** (DLMF 33.9.3): for `η > 0` and `ρ ≥ 0`, with
`t = 2ηρ`, `F_ℓ(η, ρ) = C_ℓ(η) (2ℓ + 1)!/(2η)^{2ℓ+1} ρ^{−ℓ} ∑ₖ b_k t^{k/2} I_k(2√t)`, the sum
over `k = 2ℓ + 1 + j ≥ 2ℓ + 1`. -/
theorem hasSum_coulombF_besselI (ℓ : ℕ) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) :
    HasSum (fun j : ℕ =>
        ((coulombC ℓ η * (2 * ℓ + 1)! / (2 * η) ^ (2 * ℓ + 1) * ρ ^ (-(ℓ : ℤ)) *
            coulombBesselCoeff ℓ η j * Real.sqrt (2 * η * ρ) ^ (2 * ℓ + 1 + j) : ℝ) : ℂ) *
          Complex.besselI (2 * ℓ + 1 + j : ℕ) (2 * Real.sqrt (2 * η * ρ)))
      (coulombF ℓ η ρ) := by
  rw [← coulombFComplex_ofReal]
  refine (hasSum_coulombFComplex_buchholz ℓ hη.ne' ρ).congr_fun fun j ↦ ?_
  set s := Real.sqrt (2 * η * ρ)
  have hs : s ^ 2 = 2 * η * ρ := Real.sq_sqrt (by positivity)
  rw [besselI_def]
  simpa only [one_pow, one_mul, ofReal_one] using
    (coulombBesselSummand_eq_buchholz ℓ j (η := η) (mul_ne_zero two_ne_zero hη.ne') hs
      (one_mul _))

/-- **The expansion in Bessel functions** (DLMF 33.9.4 with the sign `(−1)^{k+1}` of its `k`-th
term, which DLMF omits): for `η < 0` and `ρ ≥ 0`, with `t = 2|η|ρ`,
`F_ℓ(η, ρ) = C_ℓ(η) (2ℓ + 1)!/(2|η|)^{2ℓ+1} ρ^{−ℓ} ∑ₖ (−1)^{k+1} b_k t^{k/2} J_k(2√t)`, the sum
over `k = 2ℓ + 1 + j ≥ 2ℓ + 1`, where `(−1)^{k+1} = (−1)ʲ`. -/
theorem hasSum_coulombF_besselJ (ℓ : ℕ) {η ρ : ℝ} (hη : η < 0) (hρ : 0 ≤ ρ) :
    HasSum (fun j : ℕ =>
        (((-1) ^ j * coulombC ℓ η * (2 * ℓ + 1)! / (2 * |η|) ^ (2 * ℓ + 1) * ρ ^ (-(ℓ : ℤ)) *
            coulombBesselCoeff ℓ η j * Real.sqrt (2 * |η| * ρ) ^ (2 * ℓ + 1 + j) : ℝ) : ℂ) *
          Complex.besselJ (2 * ℓ + 1 + j : ℕ) (2 * Real.sqrt (2 * |η| * ρ)))
      (coulombF ℓ η ρ) := by
  rw [← coulombFComplex_ofReal]
  refine (hasSum_coulombFComplex_buchholz ℓ hη.ne ρ).congr_fun fun j ↦ ?_
  set s := Real.sqrt (2 * |η| * ρ)
  have hs : s ^ 2 = 2 * |η| * ρ := Real.sq_sqrt (by positivity)
  have hε : -1 * (2 * |η|) = 2 * η := by rw [abs_of_neg hη]; ring
  simp only [besselJ_def]
  simpa only [ofReal_neg, ofReal_one, neg_one_mul] using
    (coulombBesselSummand_eq_buchholz ℓ j (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hη.ne))
      hs hε)

end TauCeti
