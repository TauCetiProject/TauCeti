/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity

/-!
# Watson's identities between `τ` and `2τ`

For all complex `z`, `w` and `τ` (DLMF 20.7.13–20.7.14):

  `θ₁(z|τ) θ₁(w|τ) = θ₃(z + w|2τ) θ₂(z − w|2τ) − θ₂(z + w|2τ) θ₃(z − w|2τ)`,
  `θ₃(z|τ) θ₃(w|τ) = θ₃(z + w|2τ) θ₃(z − w|2τ) + θ₂(z + w|2τ) θ₂(z − w|2τ)`.

For `τ.im ≤ 0` both sides are the junk value `0`. The second identity is Watson's product
formula for Mathlib's `jacobiTheta₂`,

  `ϑ(u|τ) ϑ(v|τ) = ϑ(u + v|2τ) ϑ(u − v|2τ) + e^{iπτ + 2πiu} ϑ(u + v + τ|2τ) ϑ(u − v + τ|2τ)`,

whose left side is the double series `∑_{j,k} e^{πi(j² + k²)τ + 2πi(ju + kv)}`, reindexed by
`(j + k, j − k)` and split by the parity of `j + k`. The first follows from the second by the
half-period translations of `z` and `w`, through the companion identity for `θ₂θ₂`.

## Main results

* `TauCeti.jacobiTheta₂_mul_jacobiTheta₂`: Watson's product formula for `jacobiTheta₂`.
* `TauCeti.jacobiThetaThree_mul_jacobiThetaThree`: DLMF 20.7.14.
* `TauCeti.jacobiThetaOne_mul_jacobiThetaOne`: DLMF 20.7.13.

The proofs are adapted from `jacobiTheta₂_mul_jacobiTheta₂`,
`jacobiThetaThreeTau_mul_jacobiThetaThreeTau`, `jacobiThetaTwoTau_mul_jacobiThetaTwoTau` and
`jacobiThetaOneTau_mul_jacobiThetaOneTau` in `DLMF/Theta/Identities/AdditionAndLanden.lean` of
B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, 20.7.13–20.7.14,
  <https://dlmf.nist.gov/20.7>.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (1.8.5)–(1.8.6), p. 18.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The parity splitting `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ`, sending `(j, k)` on the left to
`(j + k, j − k)` and on the right to `(j + k + 1, j − k)`. -/
private def parityEquivProd : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨j, k⟩ | ⟨j, k⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    · simp only [Sum.inl.injEq, Prod.mk.injEq]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs
    · simp only [Sum.elim_inl, Prod.mk.injEq]; omega
    · simp only [Sum.elim_inr, Prod.mk.injEq]; omega

/-- The product of two theta series is the double series of the products of their terms. -/
private lemma hasSum_jacobiTheta₂_term_mul {u v τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v τ)
      (jacobiTheta₂ u τ * jacobiTheta₂ v τ) :=
  (hasSum_jacobiTheta₂_term u hτ).mul (hasSum_jacobiTheta₂_term v hτ)
    (summable_mul_of_summable_norm (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff u τ).2 hτ))
      (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff v τ).2 hτ)))

/-- **Watson's product formula** for Mathlib's two-variable theta function `ϑ = jacobiTheta₂`:
`ϑ(u|τ) ϑ(v|τ) = ϑ(u + v|2τ) ϑ(u − v|2τ) + e^{iπτ + 2πiu} ϑ(u + v + τ|2τ) ϑ(u − v + τ|2τ)`.
For `τ.im ≤ 0` both sides are `0`. -/
theorem jacobiTheta₂_mul_jacobiTheta₂ (u v τ : ℂ) :
    jacobiTheta₂ u τ * jacobiTheta₂ v τ =
      jacobiTheta₂ (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ) +
        cexp (π * I * τ + 2 * π * I * u) *
          (jacobiTheta₂ (u + v + τ) (2 * τ) * jacobiTheta₂ (u - v + τ) (2 * τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by
      simpa using mul_nonpos_of_nonneg_of_nonpos (zero_le_two (α := ℝ)) hτ
    simp [jacobiTheta₂_undef _ hτ, jacobiTheta₂_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos (two_pos (α := ℝ)) hτ
  have hP := parityEquivProd.hasSum_iff.2 (hasSum_jacobiTheta₂_term_mul (u := u) (v := v) hτ)
  -- the terms with `j + k` even and odd
  have hA := hasSum_jacobiTheta₂_term_mul (u := u + v) (v := u - v) h2τ
  have hB := (hasSum_jacobiTheta₂_term_mul (u := u + v + τ) (v := u - v + τ) h2τ).mul_left
    (cexp (π * I * τ + 2 * π * I * u))
  refine hP.unique (HasSum.sum (hA.congr_fun fun p => ?_) (hB.congr_fun fun p => ?_)) <;>
  · simp only [Function.comp_apply, parityEquivProd, Equiv.coe_fn_mk, Sum.elim_inl,
      Sum.elim_inr, jacobiTheta₂_term, ← exp_add]
    congr 1
    push_cast
    ring

/-- **Watson's identity for `θ₃θ₃`** (DLMF 20.7.14): for all `z`, `w`, `τ`,
`θ₃(z|τ) θ₃(w|τ) = θ₃(z + w|2τ) θ₃(z − w|2τ) + θ₂(z + w|2τ) θ₂(z − w|2τ)`. -/
theorem jacobiThetaThree_mul_jacobiThetaThree (z w τ : ℂ) :
    jacobiThetaThree z τ * jacobiThetaThree w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) +
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) := by
  have h := jacobiTheta₂_mul_jacobiTheta₂ (z / π) (w / π) τ
  have hM : cexp (π * I * τ + 2 * π * I * (z / π)) =
      thetaMultiplier (z + w) (2 * τ) * thetaMultiplier (z - w) (2 * τ) := by
    rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
    congr 1
    field_simp
    ring
  have a1 : z / π + w / π + τ = (z + w) / π + 2 * τ / 2 := by ring
  have a2 : z / π - w / π + τ = (z - w) / π + 2 * τ / 2 := by ring
  rw [a1, a2, hM, ← add_div, ← sub_div] at h
  rw [jacobiThetaThree_def, jacobiThetaThree_def, h, jacobiThetaThree_def, jacobiThetaThree_def,
    jacobiThetaTwo_def, jacobiThetaTwo_def]
  ring

/-- Watson's identity for `θ₂θ₂`:
`θ₂(z|τ) θ₂(w|τ) = θ₃(z + w|2τ) θ₂(z − w|2τ) + θ₂(z + w|2τ) θ₃(z − w|2τ)`, from the identity for
`θ₃θ₃` at `z + πτ/2` and `−w + πτ/2`. -/
private lemma jacobiThetaTwo_mul_jacobiThetaTwo (z w τ : ℂ) :
    jacobiThetaTwo z τ * jacobiThetaTwo w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) +
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) := by
  have h := jacobiThetaThree_mul_jacobiThetaThree (z + π * τ / 2) (-w + π * τ / 2) τ
  rw [show z + π * τ / 2 + (-w + π * τ / 2) = z - w + π * (2 * τ) / 2 by ring,
    show z + π * τ / 2 - (-w + π * τ / 2) = z + w by ring, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_mul_div_two, jacobiThetaTwo_neg] at h
  -- `M(z|τ) M(−w|τ) = M(z − w|2τ)`
  have hM : thetaMultiplier z τ * thetaMultiplier (-w) τ = thetaMultiplier (z - w) (2 * τ) := by
    simp only [thetaMultiplier_def, ← exp_add]
    congr 1
    ring
  have hz := thetaMultiplier_ne_zero z τ
  have hw := thetaMultiplier_ne_zero (-w) τ
  rw [← hM] at h
  field_simp at h
  linear_combination h

/-- **Watson's identity for `θ₁θ₁`** (DLMF 20.7.13): for all `z`, `w`, `τ`,
`θ₁(z|τ) θ₁(w|τ) = θ₃(z + w|2τ) θ₂(z − w|2τ) − θ₂(z + w|2τ) θ₃(z − w|2τ)`. -/
theorem jacobiThetaOne_mul_jacobiThetaOne (z w τ : ℂ) :
    jacobiThetaOne z τ * jacobiThetaOne w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) -
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) := by
  have h := jacobiThetaTwo_mul_jacobiThetaTwo (z + π / 2) (w - π / 2) τ
  -- translation by `π = π/2 + π/2`
  have h2 (x σ : ℂ) : jacobiThetaTwo (x + π) σ = -jacobiThetaTwo x σ := by
    rw [show x + π = x + π / 2 + π / 2 by ring, jacobiThetaTwo_add_pi_div_two,
      jacobiThetaOne_add_pi_div_two]
  have h3 (x σ : ℂ) : jacobiThetaThree (x + π) σ = jacobiThetaThree x σ := by
    rw [show x + π = x + π / 2 + π / 2 by ring, jacobiThetaThree_add_pi_div_two,
      jacobiThetaFour_add_pi_div_two]
  have hw : jacobiThetaTwo (w - π / 2) τ = jacobiThetaOne w τ := by
    rw [← jacobiThetaOne_add_pi_div_two, sub_add_cancel]
  rw [show z + π / 2 + (w - π / 2) = z + w by ring,
    show z + π / 2 - (w - π / 2) = z - w + π by ring, h2, h3, hw,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination -h

end TauCeti
