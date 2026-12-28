/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

/-!
# The deck group of the antipodal cover of real projective space

The unit sphere `Sⁿ` covers real projective `n`-space as the quotient by the antipodal
action of `ℤˣ`; `TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk` records this. This
file identifies the deck transformation group of that cover.

The antipodal map is always a deck transformation, and it is never the identity because no
unit vector is its own negative. Both facts are unconditional, and come from
`IsQuotientCoveringMap.toDeckHom`, which turns an element of the acting group of
a quotient covering map into a deck transformation, together with its injectivity
`IsQuotientCoveringMap.toDeckHom_injective`.

For `1 ≤ n` the sphere is connected, so a deck transformation is determined by its value at a
single point, and `IsQuotientCoveringMap.deckMulEquiv` identifies the whole deck
group with the two-element acting group:

  `deck (mk n) ≃* ℤˣ`.

The regularity of the antipodal cover needs no connectedness hypothesis.

For `n = 0` the sphere is the two-point space `S⁰`, which is disconnected, so the argument
does not apply; the statements that need it carry the hypothesis `1 ≤ n` explicitly.

For a regular cover with path-connected total space, here for `1 ≤ n`, the deck group is a
quotient of the fundamental group of the base, so knowing that the antipodal cover is regular with
deck group of order two is the covering-space input to the computation of `π₁(RPⁿ)`.

## Main declarations

* `TauCeti.RealProjectiveSpace.antipode`: the antipodal map as a deck transformation of the
  cover `Sⁿ → RPⁿ`.
* `TauCeti.RealProjectiveSpace.antipode_ne_one`: it is not the identity.
* `TauCeti.RealProjectiveSpace.antipode_apply_ne`,
  `TauCeti.RealProjectiveSpace.eq_or_eq_antipode_of_mk_eq`,
  `TauCeti.RealProjectiveSpace.eq_or_eq_antipode_of_coverHom_eq`: it moves every point, and the
  fibres of the cover are its orbits `{x, -x}`.
* `TauCeti.RealProjectiveSpace.deckMulEquiv`: for `1 ≤ n`, the deck group of the antipodal
  cover is `ℤˣ`.
* `TauCeti.RealProjectiveSpace.eq_one_or_eq_antipode`: for `1 ≤ n`, a deck transformation of
  the antipodal cover is the identity or the antipodal map.
* `TauCeti.RealProjectiveSpace.card_deck`: for `1 ≤ n`, the deck group has two elements.
* `TauCeti.RealProjectiveSpace.isRegular_mk`: the antipodal cover is regular.
* `TauCeti.RealProjectiveSpace.coverHom_comp_antipode`: the antipode lies over the `TopCat` form
  `TauCeti.RealProjectiveSpace.coverHom` of the antipodal cover.
-/

public section

namespace TauCeti

namespace RealProjectiveSpace

open Metric Deck

noncomputable section

variable (n : ℕ)

/-- The antipodal map, as a deck transformation of the cover `Sⁿ → RPⁿ`. It is translation by
the nontrivial integer unit. -/
def antipode : deck (mk n) :=
  (isQuotientCoveringMap_mk n).toDeckHom (-1)

/-- On points, the antipodal deck transformation negates. -/
@[simp]
theorem antipode_apply (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (antipode n).val x = -x := by
  simp [antipode]

/-- On points, the inverse of the antipodal deck transformation also negates. -/
@[simp]
theorem antipode_symm_apply (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (antipode n).val.symm x = -x := by
  simp [antipode]

/-- The antipodal deck transformation is an involution. -/
@[simp]
theorem antipode_mul_self : antipode n * antipode n = 1 := by
  rw [antipode, ← map_mul]
  simp

/-- The antipodal deck transformation is its own inverse. -/
@[simp]
theorem inv_antipode : (antipode n)⁻¹ = antipode n :=
  inv_eq_of_mul_eq_one_right (antipode_mul_self n)

/-- The antipodal deck transformation is not the identity: the nontrivial integer unit is not
trivial, and translation is injective because the antipodal action is free. -/
@[simp]
theorem antipode_ne_one : antipode n ≠ 1 := by
  intro hone
  rw [antipode, ← map_one (isQuotientCoveringMap_mk n).toDeckHom] at hone
  exact absurd ((isQuotientCoveringMap_mk n).toDeckHom_injective hone) (by decide)

/-- **The deck group of the antipodal cover `Sⁿ → RPⁿ` is the two-element group `ℤˣ`**, for
`1 ≤ n`. The isomorphism sends an integer unit to the corresponding antipodal translation. -/
def deckMulEquiv (hn : 1 ≤ n) : ℤˣ ≃* deck (mk n) :=
  letI := connectedSpace_euclideanSphere (ι := Fin (n + 1)) (by rw [Fintype.card_fin]; omega)
  (isQuotientCoveringMap_mk n).deckMulEquiv

/-- On points, the deck-group isomorphism is the antipodal action. -/
@[simp]
theorem deckMulEquiv_apply (hn : 1 ≤ n) (u : ℤˣ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (deckMulEquiv n hn u).val x = u • x := by
  let := connectedSpace_euclideanSphere (ι := Fin (n + 1)) (by rw [Fintype.card_fin]; omega)
  rw [deckMulEquiv, IsQuotientCoveringMap.deckMulEquiv_apply]

/-- On points, the inverse of the deck-group isomorphism recovers the given deck
transformation. -/
@[simp]
theorem deckMulEquiv_symm_apply (hn : 1 ≤ n) (φ : deck (mk n))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (deckMulEquiv n hn).symm φ • x = φ.val x := by
  let := connectedSpace_euclideanSphere (ι := Fin (n + 1)) (by rw [Fintype.card_fin]; omega)
  rw [deckMulEquiv, IsQuotientCoveringMap.deckMulEquiv_symm_apply]

/-- The deck-group isomorphism sends the nontrivial integer unit to the antipodal map. -/
@[simp]
theorem deckMulEquiv_neg_one (hn : 1 ≤ n) : deckMulEquiv n hn (-1) = antipode n :=
  Subtype.ext (Homeomorph.ext fun x => by simp)

/-- For `1 ≤ n`, a deck transformation of the antipodal cover is either the identity or the
antipodal map. -/
theorem eq_one_or_eq_antipode (hn : 1 ≤ n) (φ : deck (mk n)) :
    φ = 1 ∨ φ = antipode n := by
  obtain ⟨u, rfl⟩ := (deckMulEquiv n hn).surjective φ
  obtain rfl | rfl := Int.units_eq_one_or u
  · exact Or.inl (map_one _)
  · exact Or.inr (deckMulEquiv_neg_one n hn)

/-- For `1 ≤ n`, the deck group of the antipodal cover has exactly two elements. -/
theorem card_deck (hn : 1 ≤ n) : Nat.card (deck (mk n)) = 2 := by
  rw [← Nat.card_congr (deckMulEquiv n hn).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- The antipodal cover `Sⁿ → RPⁿ` is regular: its deck group acts transitively on every
fibre. Unlike the identification of the deck group, this needs no connectedness. -/
theorem isRegular_mk : IsRegular (mk n) :=
  IsQuotientCoveringMap.isRegular (isQuotientCoveringMap_mk n)

/-- The antipodal deck transformation is a map over `RPⁿ`, as a continuous map and against
`coverHom`. -/
theorem coverHom_comp_antipode :
    ⇑(coverHom n) ∘
        ⇑((antipode n).val.toContinuousMap : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, _)) =
      ⇑(coverHom n) := by
  funext x
  rw [Function.comp_apply, coverHom_apply, coverHom_apply]
  exact congrFun (deck.comp_eq (antipode n)) x

/-- The antipodal deck transformation moves every point of the sphere. -/
theorem antipode_apply_ne (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (antipode n).val x ≠ x := by
  rw [antipode_apply]
  exact (isQuotientCoveringMap_mk n).ne_self_of_forall_eq_neg_one_smul
    (fun y ↦ (Sphere.neg_one_smul y).symm) x

/-- Two points of the sphere over the same point of `RPⁿ` are equal or antipodal: the fibres of
the antipodal cover are the pairs `{x, -x}`. -/
theorem eq_or_eq_antipode_of_mk_eq (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : mk n y = mk n x) : y = x ∨ y = (antipode n).val x := by
  rwa [antipode_apply, ← mk_eq_mk_iff]

/-- Two points of the sphere over the same point of `RPⁿ`, read through the `TopCat` form
`coverHom` of the cover, are equal or antipodal. -/
theorem eq_or_eq_antipode_of_coverHom_eq (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : coverHom n y = coverHom n x) : y = x ∨ y = (antipode n).val x :=
  eq_or_eq_antipode_of_mk_eq n x y (by rwa [coverHom_apply, coverHom_apply] at h)

end

end RealProjectiveSpace

end TauCeti
