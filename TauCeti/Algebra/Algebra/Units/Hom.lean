/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Units and algebra homomorphisms

An algebra homomorphism induces a homomorphism on units through `Units.map`. This file records how
commutative squares of algebra homomorphisms act on units, and that the units coming from the
scalars are central.

## Main results

* `AlgHom.units_map_units_map_of_comp_eq`: a commutative square of algebra homomorphisms
  induces a commutative square on units.
* `Subgroup.range_unitsMap_algebraMap_le_center`: the scalar units are central in `Aˣ`.
* `Subgroup.subgroupOf_range_unitsMap_algebraMap_le_center`: the scalar units in a subgroup of
  `Aˣ` are central in it.
-/

public section

/-- A commutative square of algebra homomorphisms induces a commutative square on units. -/
theorem AlgHom.units_map_units_map_of_comp_eq {R A B C D : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Semiring C] [Semiring D] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
    {f : B →ₐ[R] D} {g : A →ₐ[R] B} {f' : C →ₐ[R] D} {g' : A →ₐ[R] C} (h : f.comp g = f'.comp g')
    (u : Aˣ) : Units.map f.toMonoidHom (Units.map g.toMonoidHom u) =
      Units.map f'.toMonoidHom (Units.map g'.toMonoidHom u) :=
  Units.ext (DFunLike.congr_fun h (u : A))

/-- The scalar units of an algebra are central in its group of units. -/
theorem Subgroup.range_unitsMap_algebraMap_le_center (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : (Units.map (algebraMap R A : R →* A)).range ≤ Subgroup.center Aˣ := by
  rintro _ ⟨r, rfl⟩
  exact Subgroup.mem_center_iff.2 fun g ↦ Units.ext (Algebra.commutes (r : R) (g : A)).symm

/-- The scalar units that lie in a subgroup `H` of the units of an algebra are central in `H`. -/
theorem Subgroup.subgroupOf_range_unitsMap_algebraMap_le_center {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (H : Subgroup Aˣ) :
    (Units.map (algebraMap R A : R →* A)).range.subgroupOf H ≤ Subgroup.center H :=
  fun _ hz ↦ Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext <|
    Subgroup.mem_center_iff.1 (Subgroup.range_unitsMap_algebraMap_le_center R A hz) g
