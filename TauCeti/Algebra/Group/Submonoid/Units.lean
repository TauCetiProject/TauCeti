/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.GroupTheory.Submonoid.Centralizer

/-!
# Units in submonoids

The units of a submonoid `S` of a monoid `M`, mapped into `Mˣ` by the inclusion, form the
subgroup `S.units` of units of `M` lying in `S` together with their inverses. An element of a
submonoid of a group is a unit in that submonoid exactly when its inverse also lies in the
submonoid, and left multiplication by such an element preserves membership in both directions
(`Submonoid.mul_mem_cancel_left_of_inv_mem`). The units of the image of a submonoid under a
multiplicative equivalence are the image of its units (`Submonoid.units_map_mulEquiv`). The units
of a commutative submonoid commute (`Submonoid.isMulCommutative_units`). In any monoid, a unit lies
in the units of a centralizer exactly when it lies in the centralizer. The additive versions are
stated for additive units.
-/

public section

namespace Submonoid

/-- The image of the units of a submonoid `S` in the units of the ambient monoid is
`S.units`. -/
@[to_additive
/-- The image of the additive units of an additive submonoid `S` in the additive units of the
ambient monoid is `S.addUnits`. -/]
theorem range_units_map_subtype {M : Type*} [Monoid M] (S : Submonoid M) :
    (Units.map S.subtype).range = S.units := by
  ext x
  rw [MonoidHom.mem_range, mem_units_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val.property, u.inv.property⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨S.unitsEquivUnitsType ⟨x, h₁, h₂⟩, rfl⟩

/-- The units of a monoid that lie in a commutative submonoid together with their inverse form a
commutative group. -/
@[to_additive
/-- The additive units of an additive monoid that lie in a commutative additive submonoid together
with their negative form a commutative additive group. -/]
instance isMulCommutative_units {M : Type*} [Monoid M] (S : Submonoid M) [IsMulCommutative S] :
    IsMulCommutative S.units :=
  .of_setLike_mul_comm fun _ ha _ hb ↦ Units.ext <|
    setLike_mul_comm (S.val_mem_of_mem_units ha) (S.val_mem_of_mem_units hb)

/-- An element of a submonoid of a group is a unit precisely when its inverse belongs to it. -/
@[to_additive
/-- An element of an additive submonoid of a group is an additive unit precisely when its
negative belongs to it. -/]
theorem isUnit_iff_inv_mem {G : Type*} [Group G] {S : Submonoid G} (a : S) :
    IsUnit a ↔ (a : G)⁻¹ ∈ S := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b, hab, -⟩
    have hab' : (a : G) * (b : G) = 1 := congrArg Subtype.val hab
    exact (eq_inv_of_mul_eq_one_right hab') ▸ b.property
  · intro ha
    exact ⟨⟨(a : G)⁻¹, ha⟩, Subtype.ext (mul_inv_cancel _), Subtype.ext (inv_mul_cancel _)⟩

/-- Left multiplication by an element of a submonoid of a group whose inverse also lies in the
submonoid preserves membership in both directions. -/
@[to_additive
/-- Left addition of an element of an additive submonoid of a group whose negative also lies in
the submonoid preserves membership in both directions. -/]
theorem mul_mem_cancel_left_of_inv_mem {G : Type*} [Group G] {S : Submonoid G} {x y : G}
    (hx : x ∈ S) (hx' : x⁻¹ ∈ S) : x * y ∈ S ↔ y ∈ S :=
  ⟨fun h ↦ by simpa using mul_mem hx' h, mul_mem hx⟩

/-- The units of the image of a submonoid `S` under a multiplicative equivalence `e` are the image
of the units of `S` under the induced equivalence of unit groups. -/
@[to_additive
/-- The additive units of the image of an additive submonoid `S` under an additive equivalence `e`
are the image of the additive units of `S` under the induced equivalence of additive unit
groups. -/]
theorem units_map_mulEquiv {M N : Type*} [Monoid M] [Monoid N] (S : Submonoid M) (e : M ≃* N) :
    (S.map e).units = S.units.map (Units.mapEquiv e).toMonoidHom := by
  ext u
  rw [Subgroup.mem_map_equiv, mem_units_iff, mem_units_iff, ← map_inv, map_equiv_eq_comap_symm,
    mem_comap, mem_comap, Units.mapEquiv_symm, Units.coe_mapEquiv, Units.coe_mapEquiv]

section Centralizer

variable {M : Type*} [Monoid M]

/-- A unit lies in the units of the centralizer of a set exactly when it lies in the centralizer:
its inverse then commutes with the set too. -/
@[to_additive
/-- An additive unit lies in the additive units of the centralizer of a set exactly when it lies
in the centralizer: its negative then commutes with the set too. -/]
theorem mem_units_centralizer_iff {S : Set M} {g : Mˣ} :
    g ∈ (centralizer S).units ↔ (g : M) ∈ centralizer S := by
  rw [mem_units_iff, and_iff_left_iff_imp]
  exact fun h s hs ↦ Commute.units_inv_right (h s hs)

/-- A unit lies in the units of the centralizer of `{z}` exactly when it commutes with `z`. -/
@[to_additive
/-- An additive unit lies in the additive units of the centralizer of `{z}` exactly when it
commutes with `z`. -/]
theorem mem_units_centralizer_singleton_iff {z : M} {g : Mˣ} :
    g ∈ (centralizer {z}).units ↔ Commute (g : M) z := by
  simp only [mem_units_centralizer_iff, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨Eq.symm, Eq.symm⟩

end Centralizer

end Submonoid
