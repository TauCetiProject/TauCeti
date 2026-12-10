/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# The table of quarter-period translations

The translations `u ↦ u + K`, `u ↦ u + iK′` and `u ↦ u + K + iK′`, with `iK′ = τK`, act on the
four Neville theta functions by the letter permutations `s ↔ c, d ↔ n`, `s ↔ n, c ↔ d` and
`s ↔ d, c ↔ n`, up to constant factors and, for the shifts involving `iK′`, the theta multiplier
`M(u/θ₃²(0|τ)|τ)` common to all four letters (`nevilleTheta_s_add_jacobiK`, …,
`nevilleTheta_n_add_tau_mul_jacobiK`). In each Glaisher quotient `pq = θ_p/θ_q` the multiplier
cancels, so every row of DLMF Table 22.4.3 holds for all `u`: at the poles both sides are the
junk value `0`. For `τ.im ≤ 0` all the functions are `0`.

The rows for `sn`, `cn`, `dn` at `u + K` and `u + iK′` are `jacobiSnTau_add_jacobiK`, …,
`jacobiDnTau_add_tau_mul_jacobiK`. This file adds the row at `u + K + iK′`:

  `sn(u + K + iK′) = k⁻¹ dc u`, `cn(u + K + iK′) = −i k′k⁻¹ nc u`, `dn(u + K + iK′) = i k′ sc u`,

and the three rows for each of the other nine functions `cd, sd, nd, dc, nc, sc, ns, ds, cs`.

## Main results

* `TauCeti.jacobiSnTau_add_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiCnTau_add_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiDnTau_add_jacobiK_add_tau_mul_jacobiK`: the row `K + iK′` for `sn`, `cn`, `dn`.
* `TauCeti.jacobiGlaisherTau_add_jacobiK`, `TauCeti.jacobiGlaisherTau_add_tau_mul_jacobiK`,
  `TauCeti.jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK`: the rows `K`, `iK′` and `K + iK′`
  for the other nine functions.

The letter-permutation form of the shifts is adapted from `jacobiPQOfTau_add_K`,
`jacobiPQOfTau_add_iKp` and `jacobiPQOfTau_add_K_add_iKp` in
`DLMF/JacobiElliptic/QuarterPeriodShifts.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, Table 22.4.3, <https://dlmf.nist.gov/22.4>.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.2.17)–(2.2.19), p. 28.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### Letter permutations -/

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
  change jacobiGlaisherTau .s .n τ _ = _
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
  change jacobiGlaisherTau .c .n τ _ = _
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
  change jacobiGlaisherTau .d .n τ _ = _
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-! ### The other nine functions -/

/-- The row `K` of DLMF Table 22.4.3 for the nine quotients other than `sn`, `cn`, `dn`:
`cd(u + K) = −sn u`, `sd(u + K) = k′⁻¹ cn u`, `nd(u + K) = k′⁻¹ dn u`, `dc(u + K) = −ns u`,
`nc(u + K) = −k′⁻¹ ds u`, `sc(u + K) = −k′⁻¹ cs u`, `ns(u + K) = dc u`, `ds(u + K) = k′ nc u`,
`cs(u + K) = −k′ sc u`. -/
theorem jacobiGlaisherTau_add_jacobiK (τ u : ℂ) :
    let K := jacobiK τ
    let k' := thetaComplModulus τ
    jacobiGlaisherTau .c .d τ (u + K) = -jacobiSnTau τ u ∧
      jacobiGlaisherTau .s .d τ (u + K) = k'⁻¹ * jacobiCnTau τ u ∧
      jacobiGlaisherTau .n .d τ (u + K) = k'⁻¹ * jacobiDnTau τ u ∧
      jacobiGlaisherTau .d .c τ (u + K) = -jacobiGlaisherTau .n .s τ u ∧
      jacobiGlaisherTau .n .c τ (u + K) = -k'⁻¹ * jacobiGlaisherTau .d .s τ u ∧
      jacobiGlaisherTau .s .c τ (u + K) = -k'⁻¹ * jacobiGlaisherTau .c .s τ u ∧
      jacobiGlaisherTau .n .s τ (u + K) = jacobiGlaisherTau .d .c τ u ∧
      jacobiGlaisherTau .d .s τ (u + K) = k' * jacobiGlaisherTau .n .c τ u ∧
      jacobiGlaisherTau .c .s τ (u + K) = -k' * jacobiGlaisherTau .s .c τ u := by
  intro K k'
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [K, k', jacobiGlaisherTau_add_jacobiK_letter, factorK, swapK, thetaComplModulus_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The row `iK′ = τK` of DLMF Table 22.4.3 for the nine quotients other than `sn`, `cn`, `dn`:
`cd(u + iK′) = k⁻¹ dc u`, `sd(u + iK′) = i k⁻¹ nc u`, `nd(u + iK′) = i sc u`,
`dc(u + iK′) = k cd u`, `nc(u + iK′) = i k sd u`, `sc(u + iK′) = i nd u`, `ns(u + iK′) = k sn u`,
`ds(u + iK′) = −i k cn u`, `cs(u + iK′) = −i dn u`. -/
theorem jacobiGlaisherTau_add_tau_mul_jacobiK (τ u : ℂ) :
    let K := jacobiK τ
    let k := thetaModulus τ
    jacobiGlaisherTau .c .d τ (u + τ * K) = k⁻¹ * jacobiGlaisherTau .d .c τ u ∧
      jacobiGlaisherTau .s .d τ (u + τ * K) = I * k⁻¹ * jacobiGlaisherTau .n .c τ u ∧
      jacobiGlaisherTau .n .d τ (u + τ * K) = I * jacobiGlaisherTau .s .c τ u ∧
      jacobiGlaisherTau .d .c τ (u + τ * K) = k * jacobiGlaisherTau .c .d τ u ∧
      jacobiGlaisherTau .n .c τ (u + τ * K) = I * k * jacobiGlaisherTau .s .d τ u ∧
      jacobiGlaisherTau .s .c τ (u + τ * K) = I * jacobiGlaisherTau .n .d τ u ∧
      jacobiGlaisherTau .n .s τ (u + τ * K) = k * jacobiSnTau τ u ∧
      jacobiGlaisherTau .d .s τ (u + τ * K) = -I * k * jacobiCnTau τ u ∧
      jacobiGlaisherTau .c .s τ (u + τ * K) = -I * jacobiDnTau τ u := by
  intro K k
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  simp only [K, k, jacobiGlaisherTau_add_tau_mul_jacobiK_letter, factorT, swapT,
    thetaModulus_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp only [I_sq] <;>
    ring

/-- The row `K + iK′` of DLMF Table 22.4.3 for the nine quotients other than `sn`, `cn`, `dn`:
`cd(u + K + iK′) = −k⁻¹ ns u`, `sd(u + K + iK′) = −i (kk′)⁻¹ ds u`,
`nd(u + K + iK′) = −i k′⁻¹ cs u`, `dc(u + K + iK′) = −k sn u`, `nc(u + K + iK′) = i k k′⁻¹ cn u`,
`sc(u + K + iK′) = i k′⁻¹ dn u`, `ns(u + K + iK′) = k cd u`, `ds(u + K + iK′) = i k k′ sd u`,
`cs(u + K + iK′) = −i k′ nd u`. -/
theorem jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    let K := jacobiK τ
    let k := thetaModulus τ
    let k' := thetaComplModulus τ
    jacobiGlaisherTau .c .d τ (u + K + τ * K) = -k⁻¹ * jacobiGlaisherTau .n .s τ u ∧
      jacobiGlaisherTau .s .d τ (u + K + τ * K) =
        -I * (k * k')⁻¹ * jacobiGlaisherTau .d .s τ u ∧
      jacobiGlaisherTau .n .d τ (u + K + τ * K) = -I * k'⁻¹ * jacobiGlaisherTau .c .s τ u ∧
      jacobiGlaisherTau .d .c τ (u + K + τ * K) = -k * jacobiSnTau τ u ∧
      jacobiGlaisherTau .n .c τ (u + K + τ * K) = I * k * k'⁻¹ * jacobiCnTau τ u ∧
      jacobiGlaisherTau .s .c τ (u + K + τ * K) = I * k'⁻¹ * jacobiDnTau τ u ∧
      jacobiGlaisherTau .n .s τ (u + K + τ * K) = k * jacobiGlaisherTau .c .d τ u ∧
      jacobiGlaisherTau .d .s τ (u + K + τ * K) = I * k * k' * jacobiGlaisherTau .s .d τ u ∧
      jacobiGlaisherTau .c .s τ (u + K + τ * K) = -I * k' * jacobiGlaisherTau .n .d τ u := by
  intro K k k'
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [K, k, k', jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter, factorK,
    factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp only [I_sq] <;>
    ring

end TauCeti
