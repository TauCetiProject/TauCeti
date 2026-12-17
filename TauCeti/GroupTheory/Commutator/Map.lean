/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.Commutator.Basic

/-!
# The commutator map on the central quotient

The commutator of two group elements depends only on their cosets modulo the centre. Thus it
defines a map from two copies of the central quotient to the derived subgroup. Its image in
the ambient group is exactly the set of commutators, and this image generates the derived
subgroup. The map is natural under group isomorphisms.

No commutativity or finiteness assumption is needed for the map.
-/

public section

open scoped commutatorElement

namespace TauCeti

variable (G : Type*) [Group G]

/-- The commutator of two cosets modulo the centre, as an element of the derived subgroup. -/
def commutatorMap (x y : G ⧸ Subgroup.center G) : commutator G :=
  Quotient.liftOn₂ x y
    (fun a b => ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator
      (Subgroup.mem_top a) (Subgroup.mem_top b)⟩)
    (fun _ _ _ _ hx hy => Subtype.ext <|
      MonoidHom.commutatorElement_eq_of_ker_le_center
        (p := QuotientGroup.mk' (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk'])
        (Quotient.sound hx) (Quotient.sound hy))

/-- On quotient constructors, the commutator map is the original commutator. -/
@[simp]
theorem commutatorMap_mk (a b : G) :
    commutatorMap G (a : G ⧸ Subgroup.center G) (b : G ⧸ Subgroup.center G) =
      ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top a) (Subgroup.mem_top b)⟩ :=
  (rfl)

/-- On quotient constructors, coercing the commutator map gives the ambient commutator. -/
theorem coe_commutatorMap_mk (a b : G) :
    (commutatorMap G (a : G ⧸ Subgroup.center G) (b : G ⧸ Subgroup.center G) : G) =
      ⁅a, b⁆ :=
  (rfl)

/-- The commutator map is one when its first argument is one. -/
@[simp]
theorem commutatorMap_one_left (y : G ⧸ Subgroup.center G) :
    commutatorMap G 1 y = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
  rw [← QuotientGroup.mk_one]
  apply Subtype.ext
  simp only [QuotientGroup.mk'_apply, coe_commutatorMap_mk, Subgroup.coe_one,
    commutatorElement_one_left]

/-- The commutator map is one when its second argument is one. -/
@[simp]
theorem commutatorMap_one_right (x : G ⧸ Subgroup.center G) :
    commutatorMap G x 1 = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  rw [← QuotientGroup.mk_one]
  apply Subtype.ext
  simp only [QuotientGroup.mk'_apply, coe_commutatorMap_mk, Subgroup.coe_one,
    commutatorElement_one_right]

/-- The commutator map is one on the diagonal of the central quotient. -/
@[simp]
theorem commutatorMap_self (x : G ⧸ Subgroup.center G) :
    commutatorMap G x x = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  apply Subtype.ext
  simp only [QuotientGroup.mk'_apply, coe_commutatorMap_mk, Subgroup.coe_one,
    commutatorElement_self]

/-- Swapping the arguments of the commutator map inverts its value. -/
@[simp]
theorem commutatorMap_inv (x y : G ⧸ Subgroup.center G) :
    (commutatorMap G x y)⁻¹ = commutatorMap G y x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
  apply Subtype.ext
  simp only [Subgroup.coe_inv, QuotientGroup.mk'_apply, coe_commutatorMap_mk,
    commutatorElement_inv]

/-- The image of the commutator map in the ambient group is exactly the set of commutators. -/
theorem range_commutatorMap :
    Set.range (fun p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) =>
      (commutatorMap G p.1 p.2 : G)) = commutatorSet G := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    exact ⟨a, b, by simp only [QuotientGroup.mk'_apply, coe_commutatorMap_mk]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨((a : G ⧸ Subgroup.center G), (b : G ⧸ Subgroup.center G)),
      by simp only [coe_commutatorMap_mk]⟩

/-- The values of the commutator map generate the derived subgroup. -/
theorem closure_range_commutatorMap :
    Subgroup.closure (Set.range
      (fun p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) =>
        (commutatorMap G p.1 p.2 : G))) = commutator G := by
  rw [range_commutatorMap, commutator_eq_closure]

/-- Two monoid homomorphisms out of the derived subgroup are equal when they agree on each value
of the commutator map. -/
theorem monoidHom_ext_commutatorMap {M : Type*} [Monoid M] {f g : commutator G →* M}
    (h : ∀ x y, f (commutatorMap G x y) = g (commutatorMap G x y)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense
    (s := Set.range fun p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) =>
      commutatorMap G p.1 p.2) ?_ ?_
  · apply Subgroup.map_injective (commutator G).subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    exact closure_range_commutatorMap G
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact h x y

/-- In an abelian group the commutator map is constant with value one. -/
@[simp]
theorem commutatorMap_eq_one [IsMulCommutative G] (x y : G ⧸ Subgroup.center G) :
    commutatorMap G x y = 1 := by
  apply Subtype.ext
  exact Subgroup.mem_bot.mp <|
    (commutator_eq_bot G) ▸ (commutatorMap G x y).property

end TauCeti

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

/-- An isomorphism transports the commutator map through its maps on central quotients and
derived subgroups. -/
@[simp]
theorem map_commutatorMap (e : G ≃* H) (x y : G ⧸ Subgroup.center G) :
    e.commutatorCongr (TauCeti.commutatorMap G x y) =
      TauCeti.commutatorMap H
        (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e) x)
        (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e) y) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
  apply Subtype.ext
  simp only [QuotientGroup.mk'_apply, TauCeti.commutatorMap_mk, coe_commutatorCongr_apply,
    QuotientGroup.congr_mk, map_commutatorElement]

end MulEquiv
