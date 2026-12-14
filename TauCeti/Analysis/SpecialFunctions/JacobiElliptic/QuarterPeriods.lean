/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Quarter-period translations of the Jacobian elliptic functions

The half-period translations of the Jacobi theta functions give the Neville shifts
`nevilleTheta_s_add_jacobiK`, `nevilleTheta_c_add_jacobiK`, `nevilleTheta_d_add_jacobiK`,
and `nevilleTheta_n_add_jacobiK` (DLMF §20.2). These yield
`jacobiSnTau_add_jacobiK`, `jacobiCnTau_add_jacobiK`, and `jacobiDnTau_add_jacobiK`
in terms of the Glaisher quotients `cd`, `sd`, and `nd` (DLMF Table 22.4.3).
The quotients `cd` and `sd` agree with `cn / dn` and `sn / dn` away from zeros of
the Neville theta `θ_n`, where cancelling the common denominator is valid.

The translation by the other quarter period `iK′ = τK` shifts the theta argument by `πτ/2`,
which permutes the four thetas up to the theta multiplier (`nevilleTheta_s_add_tau_mul_jacobiK`,
`nevilleTheta_c_add_tau_mul_jacobiK`, `nevilleTheta_d_add_tau_mul_jacobiK`,
`nevilleTheta_n_add_tau_mul_jacobiK`); the multiplier cancels in the quotients
`jacobiSnTau_add_tau_mul_jacobiK`, `jacobiCnTau_add_tau_mul_jacobiK` and
`jacobiDnTau_add_tau_mul_jacobiK`: `sn(u + iK′) = k⁻¹ ns(u)`, `cn(u + iK′) = −ik⁻¹ ds(u)` and
`dn(u + iK′) = −i cs(u)` for every `u` (DLMF Table 22.4.3).

The translations `u ↦ u + K`, `u ↦ u + iK′` and `u ↦ u + K + iK′` act on the four Neville theta
functions by the letter permutations `s ↔ c, d ↔ n`, `s ↔ n, c ↔ d` and `s ↔ d, c ↔ n`, up to
constant factors and, for the shifts involving `iK′`, the theta multiplier common to all four
letters. In each Glaisher quotient `pq = θ_p/θ_q` the multiplier cancels, so every row of DLMF
Table 22.4.3 holds for all `u`: at the poles both sides are the junk value `0`. For `τ.im ≤ 0`
all the functions are `0`. This gives the row at `u + K + iK′` for `sn`, `cn`, `dn`,

  `sn(u + K + iK′) = k⁻¹ dc u`, `cn(u + K + iK′) = −i k′k⁻¹ nc u`, `dn(u + K + iK′) = i k′ sc u`,

and the rows at `u + K`, `u + iK′` and `u + K + iK′` for each of the other nine functions
`cd, sd, nd, dc, nc, sc, ns, ds, cs`, one theorem per entry.

## Main results

* `TauCeti.jacobiSnTau_add_jacobiK`, `TauCeti.jacobiCnTau_add_jacobiK`,
  `TauCeti.jacobiDnTau_add_jacobiK`, `TauCeti.jacobiSnTau_add_tau_mul_jacobiK`,
  `TauCeti.jacobiCnTau_add_tau_mul_jacobiK`, `TauCeti.jacobiDnTau_add_tau_mul_jacobiK`,
  `TauCeti.jacobiSnTau_add_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiCnTau_add_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiDnTau_add_jacobiK_add_tau_mul_jacobiK`: the rows `K`, `iK′` and `K + iK′` for
  `sn`, `cn`, `dn`.
* `TauCeti.jacobiGlaisherTau_c_d_add_jacobiK`, …, `TauCeti.jacobiGlaisherTau_c_s_add_jacobiK`,
  `TauCeti.jacobiGlaisherTau_c_d_add_tau_mul_jacobiK`, …,
  `TauCeti.jacobiGlaisherTau_c_s_add_jacobiK_add_tau_mul_jacobiK`: the rows `K`, `iK′` and
  `K + iK′` for the other nine functions, named `jacobiGlaisherTau_p_q_add_…` for `pq`.

The letter-permutation form of the shifts is adapted from `jacobiPQOfTau_add_K`,
`jacobiPQOfTau_add_iKp` and `jacobiPQOfTau_add_K_add_iKp` in
`DLMF/JacobiElliptic/QuarterPeriodShifts.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, Table 22.4.3, <https://dlmf.nist.gov/22.4>.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.2.17)–(2.2.19), p. 28.
-/

public section

open scoped Real

namespace TauCeti

/-- With nonzero scale, `u ↦ u + K` shifts the normalized theta argument by `π/2`. -/
theorem add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + jacobiK τ) / jacobiThetaThree 0 τ ^ 2 = u / jacobiThetaThree 0 τ ^ 2 + π / 2 := by
  rw [jacobiK_def, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

/-- The quarter-period translation of Neville's `θ_s` to a multiple of `θ_c`
(DLMF 20.2.12). -/
theorem nevilleTheta_s_add_jacobiK (τ u : ℂ) :
    nevilleTheta .s τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_c, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_c` to a multiple of `θ_s`
(DLMF 20.2.11). -/
theorem nevilleTheta_c_add_jacobiK (τ u : ℂ) :
    nevilleTheta .c τ (u + jacobiK τ) =
      -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_s, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_d` to a multiple of `θ_n`
(DLMF 20.2.14). -/
theorem nevilleTheta_d_add_jacobiK (τ u : ℂ) :
    nevilleTheta .d τ (u + jacobiK τ) =
      (jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_n, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaThree_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_n` to a multiple of `θ_d`
(DLMF 20.2.13). -/
theorem nevilleTheta_n_add_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_d, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `sn(u + K) = cd(u)` (DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ) = jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_add_jacobiK, nevilleTheta_n_add_jacobiK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `cn(u + K) = -k′ sd(u)` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ) = -thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `dn(u + K) = k′ nd(u)` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ) = thetaComplModulus τ * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-! ### Translation by `iK′ = τK` -/

section TauShift

open Complex

/-- With nonzero scale, `u ↦ u + τK` shifts the normalized theta argument by `πτ/2`. -/
theorem add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + τ * jacobiK τ) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + π * τ / 2 := by
  rw [jacobiK_def, add_div]
  field_simp

/-- The quarter-period translation of Neville's `θ_s` by `iK′ = τK` to a multiple of `θ_n`
(DLMF 20.2.14), with `M` the theta multiplier at `ζ = u/θ₃²(0|τ)`. -/
theorem nevilleTheta_s_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .s τ (u + τ * jacobiK τ) =
      I * (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_n, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_mul_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_c` by `iK′ = τK` to a multiple of `θ_d`
(DLMF 20.2.13), with `M` the theta multiplier at `ζ = u/θ₃²(0|τ)`. -/
theorem nevilleTheta_c_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .c τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_d, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_mul_div_two]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3]

/-- The quarter-period translation of Neville's `θ_d` by `iK′ = τK` to a multiple of `θ_c`
(DLMF 20.2.12), with `M` the theta multiplier at `ζ = u/θ₃²(0|τ)`. -/
theorem nevilleTheta_d_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .d τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_c, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaThree_add_pi_mul_div_two]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3]

/-- The quarter-period translation of Neville's `θ_n` by `iK′ = τK` to a multiple of `θ_s`
(DLMF 20.2.11), with `M` the theta multiplier at `ζ = u/θ₃²(0|τ)`. -/
theorem nevilleTheta_n_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + τ * jacobiK τ) =
      I * (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_s, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_mul_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `sn(u + iK′) = k⁻¹ ns(u)`, with `iK′ = τK`
(DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + τ * jacobiK τ) = (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

/-- The quarter-period translation `cn(u + iK′) = -i k⁻¹ ds(u)`, with `iK′ = τK`
(DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + τ * jacobiK τ) =
      -I * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_n(u + τK)` carries a factor `i`; `i⁻¹ = -i` takes it out of the denominator.
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, thetaModulus_def, div_eq_mul_inv, mul_inv, inv_I]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

/-- The quarter-period translation `dn(u + iK′) = -i cs(u)`, with `iK′ = τK`
(DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + τ * jacobiK τ) = -I * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_n(u + τK)` carries a factor `i`; `i⁻¹ = -i` takes it out of the denominator.
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, div_eq_mul_inv, mul_inv, inv_I]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

end TauShift

section Table

open Complex

/-! ### The table of quarter-period translations: letter permutations -/

/-- The letter permutation `s ↔ c`, `d ↔ n` of the shift by `K`. -/
private def swapK : JacobiLetter → JacobiLetter
  | .s => .c
  | .c => .s
  | .d => .n
  | .n => .d

/-- The constant factor of `θ_p` under the shift by `K`. -/
private noncomputable def factorK : JacobiLetter → ℂ → ℂ
  | .s, τ => jacobiThetaThree 0 τ / jacobiThetaFour 0 τ
  | .c, τ => -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ)
  | .d, τ => jacobiThetaFour 0 τ / jacobiThetaThree 0 τ
  | .n, τ => jacobiThetaThree 0 τ / jacobiThetaFour 0 τ

/-- The letter permutation `s ↔ n`, `c ↔ d` of the shift by `iK′ = τK`. -/
private def swapT : JacobiLetter → JacobiLetter
  | .s => .n
  | .c => .d
  | .d => .c
  | .n => .s

/-- The constant factor of `θ_p` under the shift by `iK′ = τK`, apart from the multiplier. -/
private noncomputable def factorT : JacobiLetter → ℂ → ℂ
  | .s, τ => I * (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ)
  | .c, τ => jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ
  | .d, τ => jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ
  | .n, τ => I * (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ)

private theorem nevilleTheta_add_jacobiK_letter (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p τ (u + jacobiK τ) = factorK p τ * nevilleTheta (swapK p) τ u := by
  cases p
  · exact nevilleTheta_s_add_jacobiK τ u
  · exact nevilleTheta_c_add_jacobiK τ u
  · exact nevilleTheta_d_add_jacobiK τ u
  · exact nevilleTheta_n_add_jacobiK τ u

private theorem nevilleTheta_add_tau_mul_jacobiK_letter (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (factorT p τ * nevilleTheta (swapT p) τ u) := by
  cases p
  · rw [nevilleTheta_s_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_c_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_d_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_n_add_tau_mul_jacobiK, factorT, swapT]
    ring

/-- The shift by `K` of a Glaisher quotient, in letter-permutation form. -/
private theorem jacobiGlaisherTau_add_jacobiK_letter (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + jacobiK τ) =
      factorK p τ / factorK q τ * jacobiGlaisherTau (swapK p) (swapK q) τ u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_add_jacobiK_letter,
    nevilleTheta_add_jacobiK_letter, mul_div_mul_comm]

/-- The shift by `iK′ = τK` of a Glaisher quotient, in letter-permutation form: the theta
multiplier cancels. -/
private theorem jacobiGlaisherTau_add_tau_mul_jacobiK_letter (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + τ * jacobiK τ) =
      factorT p τ / factorT q τ * jacobiGlaisherTau (swapT p) (swapT q) τ u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_add_tau_mul_jacobiK_letter,
    nevilleTheta_add_tau_mul_jacobiK_letter,
    mul_div_mul_left _ _ (inv_ne_zero (thetaMultiplier_ne_zero _ _)), mul_div_mul_comm]

/-- The shift by `K + iK′` of a Glaisher quotient, in letter-permutation form. -/
private theorem jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter (p q : JacobiLetter)
    (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + jacobiK τ + τ * jacobiK τ) =
      factorK p τ / factorK q τ * (factorT (swapK p) τ / factorT (swapK q) τ) *
        jacobiGlaisherTau (swapT (swapK p)) (swapT (swapK q)) τ u := by
  rw [add_right_comm, jacobiGlaisherTau_add_jacobiK_letter,
    jacobiGlaisherTau_add_tau_mul_jacobiK_letter, mul_assoc]

/-! ### The row `K + iK′` for `sn`, `cn`, `dn` -/

/-- `sn(u + K + iK′) = k⁻¹ dc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiSnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-- `cn(u + K + iK′) = −i k′k⁻¹ nc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiCnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-- `dn(u + K + iK′) = i k′ sc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaComplModulus τ * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiDnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-! ### The rows `K`, `iK′` and `K + iK′` for the other nine functions -/

/-- `cd(u + K) = −sn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + jacobiK τ) = -jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `sd(u + K) = k′⁻¹ cn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + jacobiK τ) = (thetaComplModulus τ)⁻¹ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `nd(u + K) = k′⁻¹ dn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + jacobiK τ) = (thetaComplModulus τ)⁻¹ * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `dc(u + K) = −ns u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + jacobiK τ) = -jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `nc(u + K) = −k′⁻¹ ds u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + jacobiK τ) =
      -(thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `sc(u + K) = −k′⁻¹ cs u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + jacobiK τ) =
      -(thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `ns(u + K) = dc u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + jacobiK τ) = jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `ds(u + K) = k′ nc u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + jacobiK τ) =
      thetaComplModulus τ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `cs(u + K) = −k′ sc u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + jacobiK τ) =
      -thetaComplModulus τ * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `cd(u + iK′) = k⁻¹ dc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + τ * jacobiK τ) =
      (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `sd(u + iK′) = i k⁻¹ nc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + τ * jacobiK τ) =
      I * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `nd(u + iK′) = i sc u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + τ * jacobiK τ) = I * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `dc(u + iK′) = k cd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + τ * jacobiK τ) =
      thetaModulus τ * jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `nc(u + iK′) = i k sd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + τ * jacobiK τ) =
      I * thetaModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `sc(u + iK′) = i nd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + τ * jacobiK τ) = I * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `ns(u + iK′) = k sn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + τ * jacobiK τ) = thetaModulus τ * jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- `ds(u + iK′) = −i k cn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + τ * jacobiK τ) = -I * thetaModulus τ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]
  linear_combination jacobiCnTau τ u * I_sq

/-- `cs(u + iK′) = −i dn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + τ * jacobiK τ) = -I * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]
  linear_combination jacobiDnTau τ u * I_sq

/-- `cd(u + K + iK′) = −k⁻¹ ns u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -(thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- `sd(u + K + iK′) = −i (kk′)⁻¹ ds u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * (thetaModulus τ * thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination jacobiGlaisherTau .d .s τ u * I_sq

/-- `nd(u + K + iK′) = −i k′⁻¹ cs u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * (thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination jacobiGlaisherTau .c .s τ u * I_sq

/-- `dc(u + K + iK′) = −k sn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + jacobiK τ + τ * jacobiK τ) =
      -thetaModulus τ * jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- `nc(u + K + iK′) = i k k′⁻¹ cn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaModulus τ * (thetaComplModulus τ)⁻¹ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination -jacobiCnTau τ u * I_sq

/-- `sc(u + K + iK′) = i k′⁻¹ dn u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + jacobiK τ + τ * jacobiK τ) =
      I * (thetaComplModulus τ)⁻¹ * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination -jacobiDnTau τ u * I_sq

/-- `ns(u + K + iK′) = k cd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + jacobiK τ + τ * jacobiK τ) =
      thetaModulus τ * jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- `ds(u + K + iK′) = i k k′ sd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaModulus τ * thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- `cs(u + K + iK′) = −i k′ nd u`, with `iK′ = τK` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

end Table

end TauCeti
