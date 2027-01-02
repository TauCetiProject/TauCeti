/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Data.Int.Equiv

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
* `TauCeti.jacobiThetaTwo_mul_jacobiThetaTwo`: the companion identity for `θ₂θ₂`.
* `TauCeti.jacobiThetaOne_mul_jacobiThetaOne`: DLMF 20.7.13.
* `TauCeti.jacobiThetaFour_mul_jacobiThetaFour`: the companion identity for `θ₄θ₄`.
* `TauCeti.jacobiThetaThree_zero_sq`, `TauCeti.jacobiThetaFour_zero_sq`: the theta constants at
  `τ` from those at `2τ`, `θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)` and
  `θ₄²(0|τ) = θ₃²(0|2τ) − θ₂²(0|2τ)`, the identities for `θ₃θ₃` and `θ₄θ₄` at `z = w = 0`.
* `TauCeti.jacobiThetaTwo_sq_sub_jacobiThetaOne_sq`,
  `TauCeti.jacobiThetaTwo_sq_add_jacobiThetaOne_sq`: `θ₂²(z|τ) ∓ θ₁²(z|τ)` is
  `2 θ₂(2z|2τ) θ₃(0|2τ)`, respectively `2 θ₃(2z|2τ) θ₂(0|2τ)`, the identities for `θ₂θ₂` and
  `θ₁θ₁` at `w = z`.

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
  · simp only [Function.comp_apply, parityEquivProd_inl, parityEquivProd_inr,
      jacobiTheta₂_term, ← exp_add]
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
`θ₂(z|τ) θ₂(w|τ) = θ₃(z + w|2τ) θ₂(z − w|2τ) + θ₂(z + w|2τ) θ₃(z − w|2τ)`. -/
theorem jacobiThetaTwo_mul_jacobiThetaTwo (z w τ : ℂ) :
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
  have hw : jacobiThetaTwo (w - π / 2) τ = jacobiThetaOne w τ := by
    rw [← jacobiThetaOne_add_pi_div_two, sub_add_cancel]
  rw [show z + π / 2 + (w - π / 2) = z + w by ring,
    show z + π / 2 - (w - π / 2) = z - w + π by ring,
    jacobiThetaTwo_add_pi, jacobiThetaThree_add_pi, hw,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination -h

/-- Watson's identity for `θ₄θ₄`: for all `z`, `w`, `τ`,
`θ₄(z|τ) θ₄(w|τ) = θ₃(z + w|2τ) θ₃(z − w|2τ) − θ₂(z + w|2τ) θ₂(z − w|2τ)`. -/
theorem jacobiThetaFour_mul_jacobiThetaFour (z w τ : ℂ) :
    jacobiThetaFour z τ * jacobiThetaFour w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) -
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) := by
  have h := jacobiThetaThree_mul_jacobiThetaThree (z + π / 2) (w + π / 2) τ
  rw [show z + π / 2 + (w + π / 2) = z + w + π by ring, add_sub_add_right_eq_sub,
    jacobiThetaThree_add_pi, jacobiThetaTwo_add_pi, jacobiThetaThree_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two] at h
  linear_combination h

/-- `θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)` for all `τ` (Lawden (1.8.5)): Watson's identity for
`θ₃θ₃` at `z = w = 0`. -/
theorem jacobiThetaThree_zero_sq (τ : ℂ) :
    jacobiThetaThree 0 τ ^ 2 = jacobiThetaThree 0 (2 * τ) ^ 2 + jacobiThetaTwo 0 (2 * τ) ^ 2 := by
  have h := jacobiThetaThree_mul_jacobiThetaThree 0 0 τ
  rw [add_zero, sub_zero] at h
  linear_combination h

/-- `θ₄²(0|τ) = θ₃²(0|2τ) − θ₂²(0|2τ)` for all `τ` (Lawden (1.8.6)): Watson's identity for
`θ₄θ₄` at `z = w = 0`. -/
theorem jacobiThetaFour_zero_sq (τ : ℂ) :
    jacobiThetaFour 0 τ ^ 2 = jacobiThetaThree 0 (2 * τ) ^ 2 - jacobiThetaTwo 0 (2 * τ) ^ 2 := by
  have h := jacobiThetaFour_mul_jacobiThetaFour 0 0 τ
  rw [add_zero, sub_zero] at h
  linear_combination h

/-- `θ₂²(z|τ) − θ₁²(z|τ) = 2 θ₂(2z|2τ) θ₃(0|2τ)` for all `z`, `τ`: the identities for `θ₂θ₂` and
`θ₁θ₁` at `w = z`, subtracted. -/
theorem jacobiThetaTwo_sq_sub_jacobiThetaOne_sq (z τ : ℂ) :
    jacobiThetaTwo z τ ^ 2 - jacobiThetaOne z τ ^ 2 =
      2 * jacobiThetaTwo (2 * z) (2 * τ) * jacobiThetaThree 0 (2 * τ) := by
  have h2 := jacobiThetaTwo_mul_jacobiThetaTwo z z τ
  have h1 := jacobiThetaOne_mul_jacobiThetaOne z z τ
  rw [sub_self, ← two_mul] at h2 h1
  linear_combination h2 - h1

/-- `θ₂²(z|τ) + θ₁²(z|τ) = 2 θ₃(2z|2τ) θ₂(0|2τ)` for all `z`, `τ`: the identities for `θ₂θ₂` and
`θ₁θ₁` at `w = z`, added. -/
theorem jacobiThetaTwo_sq_add_jacobiThetaOne_sq (z τ : ℂ) :
    jacobiThetaTwo z τ ^ 2 + jacobiThetaOne z τ ^ 2 =
      2 * jacobiThetaThree (2 * z) (2 * τ) * jacobiThetaTwo 0 (2 * τ) := by
  have h2 := jacobiThetaTwo_mul_jacobiThetaTwo z z τ
  have h1 := jacobiThetaOne_mul_jacobiThetaOne z z τ
  rw [sub_self, ← two_mul] at h2 h1
  linear_combination h2 + h1

end TauCeti
