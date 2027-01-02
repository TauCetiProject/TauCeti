/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.RingTheory.Adjoin.Unit

/-!
# The group of units of a subalgebra

The units of an algebra `A` that lie in a subalgebra `E` together with their inverse form the
subgroup `E.toSubmonoid.units` of `Aˣ`. If `A` is integral over the base ring, for instance a
finite algebra, the condition on the inverse is automatic. If `E` is commutative, so is its group of
units.

## Main definitions

* `Subalgebra.unitsHom`: the homomorphism from `E.toSubmonoid.units` to `E`.

## Main results

* `Subalgebra.mem_units_iff_val_mem`: in an integral algebra, a unit belongs to the group of units
  of `E` exactly when it lies in `E`.
* `Subalgebra.unitsHom_injective`, `Subalgebra.isUnit_iff_exists_unitsHom_eq`: the homomorphism
  `Subalgebra.unitsHom` is injective, and its image consists of the units of `E`.
* `Subalgebra.isMulCommutative_units`: the units of a commutative subalgebra commute.
-/

public section

namespace Subalgebra

/-- A unit of an integral algebra, for instance of a finite algebra over a commutative ring, belongs
to the group of units of a subalgebra `E` exactly when it lies in `E`. Its inverse then lies in `E`
as well. -/
@[simp]
theorem mem_units_iff_val_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsIntegral R A] (E : Subalgebra R A) {x : Aˣ} :
    x ∈ E.toSubmonoid.units ↔ (x : A) ∈ E :=
  ⟨E.val_mem_of_mem_units, fun h ↦ E.mem_units_of_val_mem_inv_val_mem h
    (Algebra.adjoin_le (Set.singleton_subset_iff.2 h)
      (x.inv_mem_adjoin_of_isIntegral_inv (Algebra.IsIntegral.isIntegral (R := R) _)))⟩

/-- The inclusion in a subalgebra `E` of the group of the units of the algebra that lie in `E`
together with their inverse. -/
def unitsHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (E : Subalgebra R A) :
    E.toSubmonoid.units →* E :=
  ((Units.coeHom A).comp E.toSubmonoid.units.subtype).codRestrict E
    fun t ↦ E.val_mem_of_mem_units t.property

@[simp]
theorem coe_unitsHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) (t : E.toSubmonoid.units) :
    (E.unitsHom t : A) = (t : Aˣ) :=
  (rfl)

/-- The map `Subalgebra.unitsHom` is the equivalence `Submonoid.unitsEquivUnitsType` with the units
of `E`, followed by the inclusion of the units in `E`. -/
theorem val_unitsEquivUnitsType_eq_unitsHom {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (E : Subalgebra R A) (t : E.toSubmonoid.units) :
    (E.toSubmonoid.unitsEquivUnitsType t).val = E.unitsHom t :=
  -- `E` and `E.toSubmonoid` are the same monoid by definition.
  Subtype.ext <| by
    rw [E.coe_unitsHom, Submonoid.val_unitsEquivUnitsType_apply_coe, Units.coeHom_apply]

theorem unitsHom_injective {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) : Function.Injective E.unitsHom := fun t t' h ↦
  Subtype.ext <| Units.ext <| by rw [← E.coe_unitsHom, h, E.coe_unitsHom]

@[simp]
theorem isUnit_unitsHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) (t : E.toSubmonoid.units) : IsUnit (E.unitsHom t) :=
  (Group.isUnit t).map E.unitsHom

/-- The units of a subalgebra `E` are the images of the units of the algebra that lie in `E`
together with their inverse. -/
theorem isUnit_iff_exists_unitsHom_eq {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) {e : E} : IsUnit e ↔ ∃ t, E.unitsHom t = e := by
  -- `E` and `E.toSubmonoid` are the same monoid by definition, so `he.unit` is a unit of both.
  refine ⟨fun he ↦ ⟨E.unitsEquivUnitsType.symm he.unit, ?_⟩, ?_⟩
  · rw [← val_unitsEquivUnitsType_eq_unitsHom, MulEquiv.apply_symm_apply, he.unit_spec]
  · rintro ⟨t, rfl⟩
    exact E.isUnit_unitsHom t

/-- The units of a commutative subalgebra form a commutative group. -/
instance isMulCommutative_units {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) [IsMulCommutative E] : IsMulCommutative E.toSubmonoid.units :=
  have : IsMulCommutative E.toSubmonoid :=
    .of_setLike_mul_comm fun _ ha _ hb ↦ setLike_mul_comm (s := E) ha hb
  E.toSubmonoid.isMulCommutative_units

end Subalgebra
