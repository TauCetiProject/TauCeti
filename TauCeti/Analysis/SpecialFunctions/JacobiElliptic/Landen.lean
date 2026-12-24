/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Watson

/-!
# Landen's transformations of the Jacobian elliptic functions

The changes of parameter `τ ↦ 2τ` and `τ ↦ τ/2` for the Jacobian elliptic functions
`sn`, `cn`, `dn` of `TauCeti.jacobiSnTau` (DLMF §22.7).

**The descending transformation** (Landen's, DLMF 22.7.1–22.7.4). With `k₁ = k(2τ)` and
`k′ = k′(τ)`, one has `k₁ = (1 - k′)/(1 + k′)` and `(1 + k₁) K(2τ) = K(τ)`, and for all `w`,
writing the functions on the right at `(w|2τ)`,

  `sn((1 + k₁) w|τ) = (1 + k₁) sn/(1 + k₁ sn²)`,
  `cn((1 + k₁) w|τ) = cn dn/(1 + k₁ sn²)`,
  `dn((1 + k₁) w|τ) = (dn² - (1 - k₁))/(1 + k₁ - dn²)`,

the first for all `w` and the other two wherever `θ_n(w|2τ)` does not vanish. The two
denominators vanish together, since `1 + k₁ - dn² = k₁ (1 + k₁ sn²)`, and where they vanish both
sides are `0`.

**The ascending transformation** (Gauss's, DLMF 22.7.5–22.7.8). With `k₂ = k(τ/2)` and
`k₂′ = k′(τ/2)`, one has `k₂′ = (1 - k)/(1 + k)` for `k = k(τ)`, and for all `w`, writing the
functions on the right at `(w|τ/2)`,

  `sn((1 + k₂′) w|τ) = (1 + k₂′) sn cn/dn`,
  `cn((1 + k₂′) w|τ) = (1 + k₂′)(dn² - k₂′)/(k₂² dn)`,
  `dn((1 + k₂′) w|τ) = (1 - k₂′)(dn² + k₂′)/(k₂² dn)`,

for all `τ` and `w`: at the poles and at the zeros of `dn(w|τ/2)` both sides are `0`.

Both are quotients of identities between Neville's theta functions, valid for all `w` and `τ`:

  `θ_s((1 + k₁) w|τ) = (1 + k₁) θ_s θ_n`,  `θ_c((1 + k₁) w|τ) = θ_c θ_d`,
  `θ_d((1 + k₁) w|τ) = θ_n² - k₁ θ_s²`,  `θ_n((1 + k₁) w|τ) = θ_n² + k₁ θ_s²`

at `(w|2τ)`, and

  `θ_s((1 + k₂′) w|τ) = (1 + k₂′) θ_s θ_c`,  `θ_c((1 + k₂′) w|τ) = θ_c² - k₂′ θ_s²`,
  `θ_d((1 + k₂′) w|τ) = θ_c² + k₂′ θ_s²`,  `θ_n((1 + k₂′) w|τ) = θ_d θ_n`

at `(w|τ/2)`. The scaling of the argument is the one that makes the theta arguments agree:
`(1 + k₁) θ₃²(0|2τ) = θ₃²(0|τ)` and `(1 + k₂′) θ₃²(0|τ/2) = 2 θ₃²(0|τ)`, by Watson's identities
`θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)` and the arithmetic-mean half of the AGM step. The theta
identities are then the product forms of the theta functions between `τ` and `2τ`
(`TauCeti.two_mul_jacobiThetaOne_mul_jacobiThetaFour`,
`TauCeti.jacobiThetaOne_mul_jacobiThetaTwo` and their companions) and Watson's identities at
`w = 0` and `w = z`.

## Main results

* `TauCeti.one_add_thetaModulus_two_mul_mul_jacobiK`: `(1 + k₁) K(2τ) = K(τ)`; the modulus law
  `k₁ = (1 - k′)/(1 + k′)` is `TauCeti.thetaModulus_two_mul`.
* `TauCeti.nevilleTheta_s_landen`, `TauCeti.nevilleTheta_c_landen`,
  `TauCeti.nevilleTheta_d_landen`, `TauCeti.nevilleTheta_n_landen`: the descending transformation
  of Neville's theta functions.
* `TauCeti.jacobiSnTau_landen`, `TauCeti.jacobiCnTau_landen`, `TauCeti.jacobiDnTau_landen`: the
  descending transformation of `sn`, `cn`, `dn`.
* `TauCeti.nevilleTheta_s_gauss`, `TauCeti.nevilleTheta_c_gauss`, `TauCeti.nevilleTheta_d_gauss`,
  `TauCeti.nevilleTheta_n_gauss`: the ascending transformation of Neville's theta functions; the
  modulus law `k₂′ = (1 - k)/(1 + k)` is `TauCeti.thetaComplModulus_div_two`.
* `TauCeti.jacobiSnTau_gauss`, `TauCeti.jacobiCnTau_gauss`, `TauCeti.jacobiDnTau_gauss`: the
  ascending transformation of `sn`, `cn`, `dn`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §3.9, (3.9.15)–(3.9.29),
  pp. 78–80.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.42, pp. 507–508.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §4.8,
  pp. 99–101.
* NIST *Digital Library of Mathematical Functions*, §22.7, <https://dlmf.nist.gov/22.7>.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The scaling of the argument -/

/-- `(1 + k(2τ)) θ₃²(0|2τ) = θ₃²(0|τ)` for every `τ`, by `θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)`. -/
private theorem one_add_thetaModulus_two_mul_mul_jacobiThetaThree_zero_sq (τ : ℂ) :
    (1 + thetaModulus (2 * τ)) * jacobiThetaThree 0 (2 * τ) ^ 2 = jacobiThetaThree 0 τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h2τ]
  have h3 := jacobiThetaThree_zero_ne_zero (τ := 2 * τ) (by simpa using hτ)
  rw [thetaModulus_def, jacobiThetaThree_zero_sq τ]
  field_simp

/-- `(1 + k′(τ)) θ₃²(0|τ) = 2 θ₃²(0|2τ)` for every `τ`: the arithmetic-mean half of the AGM
step. -/
private theorem one_add_thetaComplModulus_mul_jacobiThetaThree_zero_sq (τ : ℂ) :
    (1 + thetaComplModulus τ) * jacobiThetaThree 0 τ ^ 2 = 2 * jacobiThetaThree 0 (2 * τ) ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h2τ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [thetaComplModulus_def, ← jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq]
  field_simp

/-- **The quarter period under Landen's transformation**: `(1 + k(2τ)) K(2τ) = K(τ)` for every
`τ` (DLMF §19.8(ii)). -/
theorem one_add_thetaModulus_two_mul_mul_jacobiK (τ : ℂ) :
    (1 + thetaModulus (2 * τ)) * jacobiK (2 * τ) = jacobiK τ := by
  rw [jacobiK_def, jacobiK_def]
  linear_combination (π / 2 : ℂ) * one_add_thetaModulus_two_mul_mul_jacobiThetaThree_zero_sq τ

/-- The theta argument `u/θ₃²(0|τ)` of `u = (1 + k(2τ)) w` is the theta argument
`w/θ₃²(0|2τ)` of `w`. -/
private theorem one_add_thetaModulus_two_mul_mul_div (τ w : ℂ) :
    (1 + thetaModulus (2 * τ)) * w / jacobiThetaThree 0 τ ^ 2 =
      w / jacobiThetaThree 0 (2 * τ) ^ 2 := by
  rw [← one_add_thetaModulus_two_mul_mul_jacobiThetaThree_zero_sq τ,
    mul_div_mul_left _ _ (one_add_thetaModulus_ne_zero _)]

/-- The theta argument `u/θ₃²(0|2τ)` of `u = (1 + k′(τ)) w` is twice the theta argument
`w/θ₃²(0|τ)` of `w`. -/
private theorem one_add_thetaComplModulus_mul_div (τ w : ℂ) :
    (1 + thetaComplModulus τ) * w / jacobiThetaThree 0 (2 * τ) ^ 2 =
      2 * (w / jacobiThetaThree 0 τ ^ 2) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h2τ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h3' := jacobiThetaThree_zero_ne_zero (τ := 2 * τ) (by simpa using hτ)
  rw [div_eq_iff (pow_ne_zero 2 h3')]
  field_simp
  linear_combination w * one_add_thetaComplModulus_mul_jacobiThetaThree_zero_sq τ

/-! ### The descending transformation of Neville's theta functions -/

/-- **Landen's transformation of `θ_s`**: with `k₁ = k(2τ)`,
`θ_s((1 + k₁) w|τ) = (1 + k₁) θ_s(w|2τ) θ_n(w|2τ)` for all `τ` and `w`. -/
theorem nevilleTheta_s_landen (τ w : ℂ) :
    nevilleTheta .s τ ((1 + thetaModulus (2 * τ)) * w) =
      (1 + thetaModulus (2 * τ)) * nevilleTheta .s (2 * τ) w * nevilleTheta .n (2 * τ) w := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a2 := jacobiThetaTwo_zero_ne_zero hτ
  have a4 := jacobiThetaFour_zero_ne_zero hτ
  have b2 := jacobiThetaTwo_zero_ne_zero h2τ
  have b3 := jacobiThetaThree_zero_ne_zero h2τ
  have b4 := jacobiThetaFour_zero_ne_zero h2τ
  rw [nevilleTheta_s, nevilleTheta_s, nevilleTheta_n, one_add_thetaModulus_two_mul_mul_div]
  set ζ := w / jacobiThetaThree 0 (2 * τ) ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaModulus_def]
  field_simp
  -- `2 θ₁(ζ|2τ) θ₄(ζ|2τ) = θ₂(0|τ) θ₁(ζ|τ)` and relations between the theta constants
  have hA := two_mul_jacobiThetaOne_mul_jacobiThetaFour ζ τ
  have hB := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 τ
  have hG := jacobiThetaThree_zero_mul_jacobiThetaFour_zero τ
  have hS := jacobiThetaThree_zero_sq τ
  linear_combination (-jacobiThetaThree 0 τ * jacobiThetaOne ζ τ * jacobiThetaTwo 0 (2 * τ) *
      jacobiThetaThree 0 (2 * τ)) * hG +
    jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ * jacobiThetaOne ζ (2 * τ) *
      jacobiThetaFour ζ (2 * τ) * hS -
    jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree 0 τ ^ 2 / 2 * hA +
    jacobiThetaThree 0 τ ^ 2 * jacobiThetaFour 0 τ * jacobiThetaOne ζ τ / 2 * hB

/-- **Landen's transformation of `θ_c`**: with `k₁ = k(2τ)`,
`θ_c((1 + k₁) w|τ) = θ_c(w|2τ) θ_d(w|2τ)` for all `τ` and `w`. -/
theorem nevilleTheta_c_landen (τ w : ℂ) :
    nevilleTheta .c τ ((1 + thetaModulus (2 * τ)) * w) =
      nevilleTheta .c (2 * τ) w * nevilleTheta .d (2 * τ) w := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a2 := jacobiThetaTwo_zero_ne_zero hτ
  have b2 := jacobiThetaTwo_zero_ne_zero h2τ
  have b3 := jacobiThetaThree_zero_ne_zero h2τ
  rw [nevilleTheta_c, nevilleTheta_c, nevilleTheta_d, one_add_thetaModulus_two_mul_mul_div]
  set ζ := w / jacobiThetaThree 0 (2 * τ) ^ 2
  field_simp
  -- `2 θ₂(ζ|2τ) θ₃(ζ|2τ) = θ₂(0|τ) θ₂(ζ|τ)`, at `ζ` and at `0`
  have hB := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 τ
  have hB' := two_mul_jacobiThetaTwo_mul_jacobiThetaThree ζ τ
  linear_combination jacobiThetaTwo ζ τ / 2 * hB - jacobiThetaTwo 0 τ / 2 * hB'

/-- **Landen's transformation of `θ_d`**: with `k₁ = k(2τ)`,
`θ_d((1 + k₁) w|τ) = θ_n(w|2τ)² - k₁ θ_s(w|2τ)²` for all `τ` and `w`. -/
theorem nevilleTheta_d_landen (τ w : ℂ) :
    nevilleTheta .d τ ((1 + thetaModulus (2 * τ)) * w) =
      nevilleTheta .n (2 * τ) w ^ 2 - thetaModulus (2 * τ) * nevilleTheta .s (2 * τ) w ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a3 := jacobiThetaThree_zero_ne_zero hτ
  have b2 := jacobiThetaTwo_zero_ne_zero h2τ
  have b3 := jacobiThetaThree_zero_ne_zero h2τ
  have b4 := jacobiThetaFour_zero_ne_zero h2τ
  rw [nevilleTheta_d, nevilleTheta_s, nevilleTheta_n, one_add_thetaModulus_two_mul_mul_div]
  set ζ := w / jacobiThetaThree 0 (2 * τ) ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaModulus_def]
  field_simp
  -- `θ₃(ζ|τ) θ₃(0|τ) = θ₃²(ζ|2τ) + θ₂²(ζ|2τ)` and the quadratic relations at `2τ`
  have hC := jacobiThetaThree_mul_jacobiThetaThree ζ 0 τ
  rw [add_zero, sub_zero] at hC
  have hS := jacobiThetaThree_zero_sq τ
  have q3 := jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq ζ (2 * τ)
  have q2 := jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq ζ (2 * τ)
  refine mul_left_cancel₀ a3 ?_
  linear_combination jacobiThetaFour 0 (2 * τ) ^ 2 * hC + q3 + q2 -
    (jacobiThetaFour ζ (2 * τ) ^ 2 - jacobiThetaOne ζ (2 * τ) ^ 2) * hS

/-- **Landen's transformation of `θ_n`**: with `k₁ = k(2τ)`,
`θ_n((1 + k₁) w|τ) = θ_n(w|2τ)² + k₁ θ_s(w|2τ)²` for all `τ` and `w`. -/
theorem nevilleTheta_n_landen (τ w : ℂ) :
    nevilleTheta .n τ ((1 + thetaModulus (2 * τ)) * w) =
      nevilleTheta .n (2 * τ) w ^ 2 + thetaModulus (2 * τ) * nevilleTheta .s (2 * τ) w ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a4 := jacobiThetaFour_zero_ne_zero hτ
  have b2 := jacobiThetaTwo_zero_ne_zero h2τ
  have b3 := jacobiThetaThree_zero_ne_zero h2τ
  have b4 := jacobiThetaFour_zero_ne_zero h2τ
  rw [nevilleTheta_n, nevilleTheta_s, nevilleTheta_n, one_add_thetaModulus_two_mul_mul_div]
  set ζ := w / jacobiThetaThree 0 (2 * τ) ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaModulus_def]
  field_simp
  -- `θ₄(ζ|τ) θ₃(0|τ) = θ₄²(ζ|2τ) + θ₁²(ζ|2τ)`: Watson's identity at `ζ + π/2` and `0`
  have hD := jacobiThetaThree_mul_jacobiThetaThree (ζ + π / 2) 0 τ
  rw [add_zero, sub_zero, jacobiThetaThree_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at hD
  have hG := jacobiThetaThree_zero_mul_jacobiThetaFour_zero τ
  linear_combination -jacobiThetaFour ζ τ * hG + jacobiThetaFour 0 τ * hD

/-! ### The descending transformation of `sn`, `cn`, `dn` -/

/-- **Landen's transformation of `sn`** (DLMF 22.7.2): with `k₁ = k(2τ)`,
`sn((1 + k₁) w|τ) = (1 + k₁) sn(w|2τ)/(1 + k₁ sn²(w|2τ))` for all `τ` and `w`. At the poles of
`sn(w|2τ)` and where the denominator vanishes both sides are `0`. -/
theorem jacobiSnTau_landen (τ w : ℂ) :
    jacobiSnTau τ ((1 + thetaModulus (2 * τ)) * w) =
      (1 + thetaModulus (2 * τ)) * jacobiSnTau (2 * τ) w /
        (1 + thetaModulus (2 * τ) * jacobiSnTau (2 * τ) w ^ 2) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_landen, nevilleTheta_n_landen]
  rcases eq_or_ne (nevilleTheta .n (2 * τ) w) 0 with hw | hw
  · simp [hw]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hw)]
  congr 1 <;> field_simp

/-- **Landen's transformation of `cn`** (DLMF 22.7.3): with `k₁ = k(2τ)`,
`cn((1 + k₁) w|τ) = cn(w|2τ) dn(w|2τ)/(1 + k₁ sn²(w|2τ))` wherever `θ_n(w|2τ)` does not vanish.
Where the denominator vanishes both sides are `0`. -/
theorem jacobiCnTau_landen {τ w : ℂ} (hw : nevilleTheta .n (2 * τ) w ≠ 0) :
    jacobiCnTau τ ((1 + thetaModulus (2 * τ)) * w) =
      jacobiCnTau (2 * τ) w * jacobiDnTau (2 * τ) w /
        (1 + thetaModulus (2 * τ) * jacobiSnTau (2 * τ) w ^ 2) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_landen, nevilleTheta_n_landen]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hw)]
  congr 1 <;> field_simp

/-- **Landen's transformation of `dn`** (DLMF 22.7.4): with `k₁ = k(2τ)`,
`dn((1 + k₁) w|τ) = (dn²(w|2τ) - (1 - k₁))/(1 + k₁ - dn²(w|2τ))` wherever `θ_n(w|2τ)` does not
vanish. The denominator is `k₁ (1 + k₁ sn²(w|2τ))`, and where it vanishes both sides are `0`. -/
theorem jacobiDnTau_landen {τ w : ℂ} (hw : nevilleTheta .n (2 * τ) w ≠ 0) :
    jacobiDnTau τ ((1 + thetaModulus (2 * τ)) * w) =
      (jacobiDnTau (2 * τ) w ^ 2 - (1 - thetaModulus (2 * τ))) /
        (1 + thetaModulus (2 * τ) - jacobiDnTau (2 * τ) w ^ 2) := by
  have hk := thetaModulus_ne_zero (lt_of_not_ge fun h ↦ hw (nevilleTheta_undef _ h w))
  obtain ⟨-, hq, -⟩ := nevilleTheta_sq_add_sq (2 * τ) w
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_landen, nevilleTheta_n_landen]
  set k := thetaModulus (2 * τ)
  set S := nevilleTheta .s (2 * τ) w
  set D := nevilleTheta .d (2 * τ) w
  set N := nevilleTheta .n (2 * τ) w
  -- numerator and denominator are `k₁ θ_d((1 + k₁) w|τ)/N²` and `k₁ θ_n((1 + k₁) w|τ)/N²`
  have hnum : (D / N) ^ 2 - (1 - k) = k * (N ^ 2 - k * S ^ 2) / N ^ 2 := by
    field_simp
    linear_combination hq
  have hden : 1 + k - (D / N) ^ 2 = k * (N ^ 2 + k * S ^ 2) / N ^ 2 := by
    field_simp
    linear_combination -hq
  rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hw), mul_div_mul_left _ _ hk]

/-! ### The ascending transformation of Neville's theta functions -/

/-- **Gauss's transformation of `θ_s`**: with `k₂′ = k′(τ/2)`,
`θ_s((1 + k₂′) w|τ) = (1 + k₂′) θ_s(w|τ/2) θ_c(w|τ/2)` for all `τ` and `w`. -/
theorem nevilleTheta_s_gauss (τ w : ℂ) :
    nevilleTheta .s τ ((1 + thetaComplModulus (τ / 2)) * w) =
      (1 + thetaComplModulus (τ / 2)) * nevilleTheta .s (τ / 2) w * nevilleTheta .c (τ / 2) w := by
  obtain ⟨τ, rfl⟩ : ∃ σ, τ = 2 * σ := ⟨τ / 2, by ring⟩
  rw [mul_div_cancel_left₀ τ two_ne_zero]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ, thetaComplModulus_undef hτ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a2 := jacobiThetaTwo_zero_ne_zero h2τ
  have a4 := jacobiThetaFour_zero_ne_zero h2τ
  have c2 := jacobiThetaTwo_zero_ne_zero hτ
  have c3 := jacobiThetaThree_zero_ne_zero hτ
  have c4 := jacobiThetaFour_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_s, nevilleTheta_c, one_add_thetaComplModulus_mul_div]
  set ζ := w / jacobiThetaThree 0 τ ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaComplModulus_def]
  field_simp
  -- `θ₁(ζ|τ) θ₂(ζ|τ) = θ₄(0|2τ) θ₁(2ζ|2τ)` and relations between the theta constants
  have hG := jacobiThetaThree_zero_mul_jacobiThetaFour_zero τ
  have hE1 := jacobiThetaOne_mul_jacobiThetaTwo ζ τ
  have hE2 := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 τ
  have hM := jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq τ
  linear_combination jacobiThetaThree 0 (2 * τ) * jacobiThetaOne (2 * ζ) (2 * τ) *
      jacobiThetaTwo 0 τ ^ 2 * hG -
    jacobiThetaThree 0 (2 * τ) * jacobiThetaOne (2 * ζ) (2 * τ) * jacobiThetaFour 0 (2 * τ) ^ 2 *
      hE2 -
    jacobiThetaTwo 0 (2 * τ) * jacobiThetaFour 0 (2 * τ) * jacobiThetaOne ζ τ *
      jacobiThetaTwo ζ τ * hM -
    2 * jacobiThetaTwo 0 (2 * τ) * jacobiThetaThree 0 (2 * τ) ^ 2 * jacobiThetaFour 0 (2 * τ) * hE1

/-- **Gauss's transformation of `θ_c`**: with `k₂′ = k′(τ/2)`,
`θ_c((1 + k₂′) w|τ) = θ_c(w|τ/2)² - k₂′ θ_s(w|τ/2)²` for all `τ` and `w`. -/
theorem nevilleTheta_c_gauss (τ w : ℂ) :
    nevilleTheta .c τ ((1 + thetaComplModulus (τ / 2)) * w) =
      nevilleTheta .c (τ / 2) w ^ 2 -
        thetaComplModulus (τ / 2) * nevilleTheta .s (τ / 2) w ^ 2 := by
  obtain ⟨τ, rfl⟩ : ∃ σ, τ = 2 * σ := ⟨τ / 2, by ring⟩
  rw [mul_div_cancel_left₀ τ two_ne_zero]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ, thetaComplModulus_undef hτ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a2 := jacobiThetaTwo_zero_ne_zero h2τ
  have c2 := jacobiThetaTwo_zero_ne_zero hτ
  have c3 := jacobiThetaThree_zero_ne_zero hτ
  have c4 := jacobiThetaFour_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_c, nevilleTheta_s, one_add_thetaComplModulus_mul_div]
  set ζ := w / jacobiThetaThree 0 τ ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaComplModulus_def]
  field_simp
  have hE2 := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 τ
  linear_combination -jacobiThetaTwo (2 * ζ) (2 * τ) * hE2 -
    jacobiThetaTwo 0 (2 * τ) * jacobiThetaTwo_sq_sub_jacobiThetaOne_sq ζ τ

/-- **Gauss's transformation of `θ_d`**: with `k₂′ = k′(τ/2)`,
`θ_d((1 + k₂′) w|τ) = θ_c(w|τ/2)² + k₂′ θ_s(w|τ/2)²` for all `τ` and `w`. -/
theorem nevilleTheta_d_gauss (τ w : ℂ) :
    nevilleTheta .d τ ((1 + thetaComplModulus (τ / 2)) * w) =
      nevilleTheta .c (τ / 2) w ^ 2 +
        thetaComplModulus (τ / 2) * nevilleTheta .s (τ / 2) w ^ 2 := by
  obtain ⟨τ, rfl⟩ : ∃ σ, τ = 2 * σ := ⟨τ / 2, by ring⟩
  rw [mul_div_cancel_left₀ τ two_ne_zero]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ, thetaComplModulus_undef hτ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a3 := jacobiThetaThree_zero_ne_zero h2τ
  have c2 := jacobiThetaTwo_zero_ne_zero hτ
  have c3 := jacobiThetaThree_zero_ne_zero hτ
  have c4 := jacobiThetaFour_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_c, nevilleTheta_s, one_add_thetaComplModulus_mul_div]
  set ζ := w / jacobiThetaThree 0 τ ^ 2
  simp only [deriv_jacobiThetaOne_zero, thetaComplModulus_def]
  field_simp
  have hE2 := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 τ
  linear_combination -jacobiThetaThree (2 * ζ) (2 * τ) * hE2 -
    jacobiThetaThree 0 (2 * τ) * jacobiThetaTwo_sq_add_jacobiThetaOne_sq ζ τ

/-- **Gauss's transformation of `θ_n`**: with `k₂′ = k′(τ/2)`,
`θ_n((1 + k₂′) w|τ) = θ_d(w|τ/2) θ_n(w|τ/2)` for all `τ` and `w`. -/
theorem nevilleTheta_n_gauss (τ w : ℂ) :
    nevilleTheta .n τ ((1 + thetaComplModulus (τ / 2)) * w) =
      nevilleTheta .d (τ / 2) w * nevilleTheta .n (τ / 2) w := by
  obtain ⟨τ, rfl⟩ : ∃ σ, τ = 2 * σ := ⟨τ / 2, by ring⟩
  rw [mul_div_cancel_left₀ τ two_ne_zero]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [nevilleTheta_undef _ hτ, nevilleTheta_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  have a4 := jacobiThetaFour_zero_ne_zero h2τ
  have c3 := jacobiThetaThree_zero_ne_zero hτ
  have c4 := jacobiThetaFour_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_d, nevilleTheta_n, one_add_thetaComplModulus_mul_div]
  set ζ := w / jacobiThetaThree 0 τ ^ 2
  field_simp
  -- `θ₃(ζ|τ) θ₄(ζ|τ) = θ₄(0|2τ) θ₄(2ζ|2τ)` and `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`
  have hG := jacobiThetaThree_zero_mul_jacobiThetaFour_zero τ
  have hE3 := jacobiThetaThree_mul_jacobiThetaFour ζ τ
  linear_combination jacobiThetaFour (2 * ζ) (2 * τ) * hG - jacobiThetaFour 0 (2 * τ) * hE3

/-! ### The ascending transformation of `sn`, `cn`, `dn` -/

/-- **Gauss's transformation of `sn`** (DLMF 22.7.6): with `k₂′ = k′(τ/2)`,
`sn((1 + k₂′) w|τ) = (1 + k₂′) sn(w|τ/2) cn(w|τ/2)/dn(w|τ/2)` for all `τ` and `w`. At the poles
and at the zeros of `dn(w|τ/2)` both sides are `0`. -/
theorem jacobiSnTau_gauss (τ w : ℂ) :
    jacobiSnTau τ ((1 + thetaComplModulus (τ / 2)) * w) =
      (1 + thetaComplModulus (τ / 2)) * jacobiSnTau (τ / 2) w * jacobiCnTau (τ / 2) w /
        jacobiDnTau (τ / 2) w := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_gauss, nevilleTheta_n_gauss]
  rcases eq_or_ne (nevilleTheta .n (τ / 2) w) 0 with hw | hw
  · simp [hw]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hw)]
  congr 1 <;> field_simp

/-- The ascending transformation of `cn` and `dn` reduced to Neville's theta functions: with
`k₂ = k(τ/2)`, a quotient `X/(k₂² dn(w|τ/2))` is `Y/(θ_d(w|τ/2) θ_n(w|τ/2))` as soon as
`X θ_n²(w|τ/2) = k₂² Y`. -/
private theorem div_thetaModulus_sq_mul_jacobiDnTau {τ w X Y : ℂ}
    (hw : nevilleTheta .n (τ / 2) w ≠ 0)
    (h : X * nevilleTheta .n (τ / 2) w ^ 2 = thetaModulus (τ / 2) ^ 2 * Y) :
    X / (thetaModulus (τ / 2) ^ 2 * jacobiDnTau (τ / 2) w) =
      Y / (nevilleTheta .d (τ / 2) w * nevilleTheta .n (τ / 2) w) := by
  have hk := pow_ne_zero 2
    (thetaModulus_ne_zero (lt_of_not_ge fun h ↦ hw (nevilleTheta_undef _ h w)))
  have hd : thetaModulus (τ / 2) ^ 2 * jacobiDnTau (τ / 2) w * nevilleTheta .n (τ / 2) w ^ 2 =
      thetaModulus (τ / 2) ^ 2 * (nevilleTheta .d (τ / 2) w * nevilleTheta .n (τ / 2) w) := by
    simp only [jacobiGlaisherTau_def]
    field_simp
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hw), h, hd, mul_div_mul_left _ _ hk]

/-- **Gauss's transformation of `cn`** (DLMF 22.7.7): with `k₂ = k(τ/2)` and `k₂′ = k′(τ/2)`,
`cn((1 + k₂′) w|τ) = (1 + k₂′)(dn²(w|τ/2) - k₂′)/(k₂² dn(w|τ/2))` for all `τ` and `w`. At the
poles and at the zeros of `dn(w|τ/2)` both sides are `0`. -/
theorem jacobiCnTau_gauss (τ w : ℂ) :
    jacobiCnTau τ ((1 + thetaComplModulus (τ / 2)) * w) =
      (1 + thetaComplModulus (τ / 2)) * (jacobiDnTau (τ / 2) w ^ 2 - thetaComplModulus (τ / 2)) /
        (thetaModulus (τ / 2) ^ 2 * jacobiDnTau (τ / 2) w) := by
  rcases eq_or_ne (nevilleTheta .n (τ / 2) w) 0 with hw | hw
  · simp [jacobiGlaisherTau_def, nevilleTheta_n_gauss, hw]
  obtain ⟨h1, -, h3⟩ := nevilleTheta_sq_add_sq (τ / 2) w
  have hk := thetaModulus_sq_add_thetaComplModulus_sq
    (lt_of_not_ge fun h ↦ hw (nevilleTheta_undef _ h w))
  rw [div_thetaModulus_sq_mul_jacobiDnTau (Y := nevilleTheta .c (τ / 2) w ^ 2 -
    thetaComplModulus (τ / 2) * nevilleTheta .s (τ / 2) w ^ 2) hw]
  · simp only [jacobiGlaisherTau_def, nevilleTheta_c_gauss, nevilleTheta_n_gauss]
  · set k := thetaModulus (τ / 2)
    set k' := thetaComplModulus (τ / 2)
    simp only [jacobiGlaisherTau_def]
    field_simp
    linear_combination (1 + k') * h3 + k' * k ^ 2 * h1 + k' * nevilleTheta .n (τ / 2) w ^ 2 * hk

/-- **Gauss's transformation of `dn`** (DLMF 22.7.8): with `k₂ = k(τ/2)` and `k₂′ = k′(τ/2)`,
`dn((1 + k₂′) w|τ) = (1 - k₂′)(dn²(w|τ/2) + k₂′)/(k₂² dn(w|τ/2))` for all `τ` and `w`. At the
poles and at the zeros of `dn(w|τ/2)` both sides are `0`. -/
theorem jacobiDnTau_gauss (τ w : ℂ) :
    jacobiDnTau τ ((1 + thetaComplModulus (τ / 2)) * w) =
      (1 - thetaComplModulus (τ / 2)) * (jacobiDnTau (τ / 2) w ^ 2 + thetaComplModulus (τ / 2)) /
        (thetaModulus (τ / 2) ^ 2 * jacobiDnTau (τ / 2) w) := by
  rcases eq_or_ne (nevilleTheta .n (τ / 2) w) 0 with hw | hw
  · simp [jacobiGlaisherTau_def, nevilleTheta_n_gauss, hw]
  obtain ⟨h1, -, h3⟩ := nevilleTheta_sq_add_sq (τ / 2) w
  have hk := thetaModulus_sq_add_thetaComplModulus_sq
    (lt_of_not_ge fun h ↦ hw (nevilleTheta_undef _ h w))
  rw [div_thetaModulus_sq_mul_jacobiDnTau (Y := nevilleTheta .c (τ / 2) w ^ 2 +
    thetaComplModulus (τ / 2) * nevilleTheta .s (τ / 2) w ^ 2) hw]
  · simp only [jacobiGlaisherTau_def, nevilleTheta_d_gauss, nevilleTheta_n_gauss]
  · set k := thetaModulus (τ / 2)
    set k' := thetaComplModulus (τ / 2)
    simp only [jacobiGlaisherTau_def]
    field_simp
    linear_combination (1 - k') * h3 - k' * k ^ 2 * h1 - k' * nevilleTheta .n (τ / 2) w ^ 2 * hk

end TauCeti
