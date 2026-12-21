/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Submonoid.Centralizer
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Units in submonoids

The units of a submonoid `S` of a monoid `M`, mapped into `Mˣ` by the inclusion, form the
subgroup `S.units` of units of `M` lying in `S` together with their inverses. An element of a
submonoid of a group is a unit in that submonoid exactly when its inverse also lies in the
submonoid. In any monoid, a unit lies in the units of a centralizer exactly when it lies in the
centralizer. The additive versions are stated for additive units.
For a scalar multiplication by a monoid, `Submonoid.orbit_units_eq` identifies the orbits
of the units of a submonoid with those of its unit subgroup in the ambient monoid.
By `Submonoid.orbit_units_mono`, an inclusion of these subgroups gives an inclusion of orbits.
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

section Action

variable {M X : Type*} [Monoid M] [SMul M X] (S : Submonoid M)

/-- Bundling an ambient unit as a unit of the submonoid leaves its action unchanged. -/
@[to_additive (attr := simp)
/-- Bundling an ambient additive unit as an additive unit of the additive submonoid leaves its
action unchanged. -/]
theorem smul_unitsEquivUnitsType (g : S.units) (x : X) :
    S.unitsEquivUnitsType g • x = g • x := by
  change S.unitsEquivUnitsType g • x = (g : Mˣ) • x
  simp only [Units.smul_def, Submonoid.smul_def,
    val_unitsEquivUnitsType_apply_coe, Units.coeHom_apply]

/-- The units of a submonoid have the same orbits as their image in the ambient unit group. -/
@[to_additive
/-- The additive units of an additive submonoid have the same orbits as their image in the
ambient additive unit group. -/]
theorem orbit_units_eq (x : X) :
    MulAction.orbit Sˣ x = MulAction.orbit S.units x := by
  ext y
  simp only [MulAction.mem_orbit_iff]
  simpa only [S.smul_unitsEquivUnitsType] using
    S.unitsEquivUnitsType.surjective.exists (p := fun u : Sˣ ↦ u • x = y)

/-- Inclusion of the unit subgroups of two submonoids gives inclusion of their orbits. -/
@[to_additive
/-- Inclusion of the additive unit subgroups of two additive submonoids gives inclusion of their
orbits. -/]
theorem orbit_units_mono {S T : Submonoid M} (h : S.units ≤ T.units) (x : X) :
    MulAction.orbit Sˣ x ⊆ MulAction.orbit Tˣ x := by
  rw [S.orbit_units_eq, T.orbit_units_eq]
  exact MulAction.orbit_subgroup_mono h x

end Action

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
