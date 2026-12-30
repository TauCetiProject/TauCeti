/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# The third isomorphism theorem for coset spaces

For a normal subgroup `N` of `G` and an **arbitrary** subgroup `H`, the cosets of the image
`H·N/N` in `G ⧸ N` are the cosets of `H ⊔ N` in `G`. This is Noether's third isomorphism
theorem with the normality of the upper subgroup dropped: `H` is unconstrained, so neither
`(G ⧸ N) ⧸ H·N/N` nor `G ⧸ (H ⊔ N)` need carry a group structure, and what remains is a
bijection of coset spaces. Mathlib's `QuotientGroup.quotientQuotientEquivQuotient` is the
group isomorphism this generalises, stated for `N ≤ M` with `M` normal.

The bijection is what a family or a sum indexed by cosets needs. The corresponding index
equality, `Subgroup.index_map_mk'_eq_index_sup`, records only that the two coset spaces have
equal `Nat.card` — the same finite cardinality when they are finite, and jointly `0` when they
are infinite, whatever their cardinalities. It supplies no correspondence between the cosets
themselves, so it cannot reindex a family.

## Main results

* `QuotientGroup.quotientQuotientEquivQuotientSup`: the bijection
  `(G ⧸ N) ⧸ H.map (mk' N) ≃ G ⧸ (H ⊔ N)`, sending the class of `g` to the class of `g`.
* `QuotientGroup.quotientEquivQuotientMapOfLE`: for `N ≤ H`, the bijection
  `G ⧸ H ≃ (G ⧸ N) ⧸ H.map (mk' N)` in the direction of the quotient map `G → G ⧸ N`.
* `Subgroup.natCard_fixedBy_map_mk'` shows that for `N ≤ H`, passing to `G ⧸ N` preserves
  `Nat.card` of the set of cosets fixed by each element. Infinite fixed sets count as zero.
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G]

/-- The relation defining `(G ⧸ N) ⧸ H.map (mk' N)`, read on representatives: two classes modulo
`N` are congruent modulo the image of `H` exactly when their representatives are congruent modulo
`H ⊔ N`. -/
@[to_additive /-- The relation defining `(G ⧸ N) ⧸ H.map (mk' N)`, read on representatives: two
classes modulo `N` are congruent modulo the image of `H` exactly when their representatives are
congruent modulo `H ⊔ N`. -/]
private theorem mk_inv_mul_mk_mem_map_iff (H N : Subgroup G) [N.Normal] (x y : G) :
    ((x : G ⧸ N))⁻¹ * (y : G ⧸ N) ∈ H.map (QuotientGroup.mk' N) ↔ x⁻¹ * y ∈ H ⊔ N := by
  rw [sup_comm, ← QuotientGroup.comap_map_mk', Subgroup.mem_comap]
  simp

/-- **The third isomorphism theorem for coset spaces.** For a normal `N` and an *arbitrary*
subgroup `H`, the cosets of the image of `H` in `G ⧸ N` are the cosets of `H ⊔ N` in `G`, both
directions sending the class of `g` to the class of `g`.

Mathlib's `QuotientGroup.quotientQuotientEquivQuotient` is the group isomorphism this
generalises: it asks for `N ≤ M` with `M` normal, so that both sides are groups and the map is a
homomorphism. Here neither side need be a group — `H` is unconstrained — and what survives is the
bijection of coset spaces, which is what a coset-indexed sum or family needs. -/
@[to_additive /-- **The third isomorphism theorem for coset spaces**, additive version: for a
normal `N` and an arbitrary subgroup `H`, the cosets of the image of `H` in `G ⧸ N` are the
cosets of `H ⊔ N` in `G`. -/]
def quotientQuotientEquivQuotientSup (H N : Subgroup G) [N.Normal] :
    (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N) ≃ G ⧸ (H ⊔ N) where
  toFun := Quotient.lift (Subgroup.quotientMapOfLE (le_sup_right : N ≤ H ⊔ N)) <| by
    refine Quotient.ind fun x ↦ Quotient.ind fun y hxy ↦ ?_
    exact QuotientGroup.eq.mpr
      ((mk_inv_mul_mk_mem_map_iff H N x y).mp (QuotientGroup.leftRel_apply.mp hxy))
  invFun := Quotient.lift (fun g : G ↦ ((g : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)))
    fun x y hxy ↦ QuotientGroup.eq.mpr
      ((mk_inv_mul_mk_mem_map_iff H N x y).mpr (QuotientGroup.leftRel_apply.mp hxy))
  left_inv := Quotient.ind fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl
  right_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl

/-- The equivalence sends the nested class of `g` to the class of `g`. -/
@[to_additive (attr := simp) /-- The equivalence sends the nested class of `g` to the class of
`g`. -/]
theorem quotientQuotientEquivQuotientSup_mk_mk (H N : Subgroup G) [N.Normal] (g : G) :
    quotientQuotientEquivQuotientSup H N
      ((g : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) = (g : G ⧸ (H ⊔ N)) := (rfl)

/-- The inverse equivalence sends the class of `g` to the nested class of `g`. -/
@[to_additive (attr := simp) /-- The inverse equivalence sends the class of `g` to the nested
class of `g`. -/]
theorem quotientQuotientEquivQuotientSup_symm_mk (H N : Subgroup G) [N.Normal] (g : G) :
    (quotientQuotientEquivQuotientSup H N).symm (g : G ⧸ (H ⊔ N)) =
      ((g : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) := (rfl)

/-- For a normal subgroup `N` contained in `H`, the cosets of `H` in `G` are the cosets of the image
of `H` in `G ⧸ N`, the class of `g` going to the nested class of `g`. This is the inverse of
`quotientQuotientEquivQuotientSup` with `H ⊔ N` rewritten to `H`, oriented along the quotient map
`G → G ⧸ N`. -/
@[to_additive /-- For a normal subgroup `N` contained in `H`, the cosets of `H` in `G` are the
cosets of the image of `H` in `G ⧸ N`, the class of `g` going to the nested class of `g`. -/]
def quotientEquivQuotientMapOfLE {H N : Subgroup G} [N.Normal] (h : N ≤ H) :
    G ⧸ H ≃ (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N) :=
  (Subgroup.quotientEquivOfEq (sup_eq_left.mpr h)).symm.trans
    (quotientQuotientEquivQuotientSup H N).symm

/-- The equivalence sends the class of `g` to the nested class of `g`. -/
@[to_additive (attr := simp) /-- The equivalence sends the class of `g` to the nested class of
`g`. -/]
theorem quotientEquivQuotientMapOfLE_mk {H N : Subgroup G} [N.Normal] (h : N ≤ H) (g : G) :
    quotientEquivQuotientMapOfLE h (g : G ⧸ H) =
      ((g : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) := (rfl)

/-- The inverse equivalence sends the nested class of `g` to the class of `g`. -/
@[to_additive (attr := simp) /-- The inverse equivalence sends the nested class of `g` to the
class of `g`. -/]
theorem quotientEquivQuotientMapOfLE_symm_mk {H N : Subgroup G} [N.Normal] (h : N ≤ H) (g : G) :
    (quotientEquivQuotientMapOfLE h).symm
        ((g : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) = (g : G ⧸ H) := (rfl)

/-- The coset equivalence for the third isomorphism theorem intertwines left translation
with left translation by the image of the translating element. -/
@[to_additive (attr := simp) /-- The coset equivalence intertwines translation with translation
by the image of the translating element. -/]
theorem quotientEquivQuotientMapOfLE_smul {H N : Subgroup G} [N.Normal] (h : N ≤ H) (g : G)
    (x : G ⧸ H) :
    quotientEquivQuotientMapOfLE h (g • x) =
      mk' N g • quotientEquivQuotientMapOfLE h x :=
  TauCeti.apply_smul_of_apply_mk H (mk' N) (quotientEquivQuotientMapOfLE h)
    (quotientEquivQuotientMapOfLE_mk h) g x

end QuotientGroup

namespace Subgroup

open MulAction QuotientGroup

variable {G : Type*} [Group G] {H N : Subgroup G}

/-- Quotienting by a normal subgroup contained in `H` preserves `Nat.card` of the set of
cosets of `H` fixed by `g`. This value is zero for an infinite fixed set. -/
@[to_additive /-- Quotienting by a normal additive subgroup contained in `H` preserves
`Nat.card` of the set of cosets of `H` fixed by `g`. This value is zero for an infinite
fixed set. -/]
theorem natCard_fixedBy_map_mk' [N.Normal] (h : N ≤ H) (g : G) :
    Nat.card (fixedBy ((G ⧸ N) ⧸ H.map (mk' N)) (mk' N g)) =
      Nat.card (fixedBy (G ⧸ H) g) := by
  symm
  refine Nat.card_congr <| (quotientEquivQuotientMapOfLE h).subtypeEquiv fun x ↦ ?_
  rw [mem_fixedBy, mem_fixedBy, ← quotientEquivQuotientMapOfLE_smul, Equiv.apply_eq_iff_eq]

end Subgroup
