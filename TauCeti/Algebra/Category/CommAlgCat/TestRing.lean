/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Category.Ring.TestRing

/-!
# The category of test algebras over a commutative ring

For a commutative ring `A`, `TauCeti.TestRingOver A` is the full subcategory of `CommAlgCat A`
whose objects are test rings (`TauCeti.IsTestRing`). Since `forget₂ (CommAlgCat A) CommRingCat`
creates and preserves filtered colimits and `CommRingCat.isTestRing` is closed under isomorphisms
and filtered colimits, `TestRingOver A` has filtered colimits computed in `CommAlgCat A`.

## Main definitions and results

* `CommAlgCat.isTestRing A`, `CommAlgCat.isTestRing_iff`, and `TauCeti.TestRingOver A`: the object
  property and category of test `A`-algebras, with `HasFilteredColimits` and
  `TestRingOver.toTestRingCat`.
* `TauCeti.TestRingOver.restrictScalars`: restriction of scalars `TestRingOver B ⥤ TestRingOver A`
  along `f : A →+* B`.
* `TauCeti.TestRingOver.ofAlg` and `TauCeti.TestRingOver.isInitialOfSelf`: a test ring `A` is
  initial in `TestRingOver A`.
* `TauCeti.TestRingOver.structureHom`, `TauCeti.TestRingOver.structureHom_comp`, and
  `TauCeti.TestRingOver.exists_universal_restrictScalars`: universal factorization of morphisms
  into `restrictScalars (algebraMap A B)` compatible with `structureHom`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), `src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean`
(`New.Variety.TestOver.restrictScalars`, `New.Variety.TestOver.structurePt`,
`New.Variety.hasUniversalPoints_structurePt`, `New.Variety.TestOver.ofSelf`,
`New.Variety.pointMap_ofSelf_bijective`).
-/

public section

open CategoryTheory Limits

universe v u w

namespace CommAlgCat

variable (A : Type u) [CommRing A]

/-- The property of a commutative `A`-algebra of being a test ring. -/
def isTestRing : ObjectProperty (CommAlgCat.{v} A) := fun B ↦ TauCeti.IsTestRing B

/-- A commutative `A`-algebra satisfies `CommAlgCat.isTestRing A` iff it is a test ring. -/
@[simp]
theorem isTestRing_iff (B : CommAlgCat.{v} A) : isTestRing.{v} A B ↔ TauCeti.IsTestRing B :=
  Iff.rfl

/-- Being a test ring is invariant under isomorphisms of commutative `A`-algebras. -/
instance : (isTestRing.{v} A).IsClosedUnderIsomorphisms where
  of_iso e h :=
    (CommRingCat.isTestRing_iff _).mp <|
      CommRingCat.isTestRing.prop_of_iso
        ((forget₂ (CommAlgCat.{v} A) CommRingCat.{v}).mapIso e)
        ((CommRingCat.isTestRing_iff _).mpr h)

/-- Test `A`-algebras are closed under filtered colimits in `CommAlgCat A`. -/
instance {J : Type*} [Category* J] [IsFiltered J]
    [PreservesColimitsOfShape J (forget₂ (CommAlgCat.{v} A) CommRingCat.{v})]
    [PreservesColimitsOfShape J (forget CommRingCat.{v})] :
    (isTestRing.{v} A).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le _ := fun ⟨h⟩ ↦
    have (j : J) : TauCeti.IsTestRing
        ((h.diag ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v}).obj j) := h.prop_diag_obj j
    TauCeti.IsTestRing.of_isColimit
      (isColimitOfPreserves (forget₂ (CommAlgCat.{v} A) CommRingCat.{v}) h.isColimit)

end CommAlgCat

namespace TauCeti

/-- The category of test `A`-algebras: the full subcategory of `CommAlgCat A` on test rings. -/
abbrev TestRingOver (A : Type u) [CommRing A] : Type (max u (v + 1)) :=
  (CommAlgCat.isTestRing.{v} A).FullSubcategory

namespace TestRingOver
variable {A : Type u} [CommRing A]

/-- The underlying ring of an object of `TestRingOver A` is a test ring. -/
instance (B : TestRingOver.{v} A) : IsTestRing B.obj :=
  (CommAlgCat.isTestRing_iff A B.obj).mp B.property

/-- The category `TestRingOver A` has filtered colimits, computed in `CommAlgCat A`. -/
noncomputable instance : HasFilteredColimits (TestRingOver.{v} A) where
  HasColimitsOfShape _ _ _ := inferInstance

/-- The forgetful functor from test `A`-algebras to test rings. -/
abbrev toTestRingCat (A : Type u) [CommRing A] : TestRingOver.{v} A ⥤ TestRingCat.{v} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v})
    fun B ↦ (CommRingCat.isTestRing_iff _).mpr ((CommAlgCat.isTestRing_iff A B.obj).mp B.property)

/-- Restriction of scalars `TestRingOver B ⥤ TestRingOver A` along `f : A →+* B`. -/
noncomputable abbrev restrictScalars {B : Type w} [CommRing B] (f : A →+* B) :
    TestRingOver.{v} B ⥤ TestRingOver.{v} A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars.{v} f)
    fun C ↦ (CommAlgCat.isTestRing_iff A _).mpr ((CommAlgCat.isTestRing_iff B C.obj).mp C.property)

/-- A test `A`-algebra `B` viewed as an object of `TestRingOver A`. -/
abbrev ofAlg (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsTestRing B] :
    TestRingOver.{v} A :=
  ⟨CommAlgCat.of A B, (CommAlgCat.isTestRing_iff A _).mpr inferInstance⟩

/-- A test ring `A` is initial in `TestRingOver A`: every test `A`-algebra admits a unique
morphism from `ofAlg A A`, given by its structure map. -/
def isInitialOfSelf (A : Type u) [CommRing A] [IsTestRing A] : IsInitial (ofAlg A A) :=
  IsInitial.ofUniqueHom
    (fun C ↦ ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.ofId A C.obj))) fun _ _ ↦ by ext

/-- For a test `A`-algebra `B` and a test `B`-algebra `D`, the canonical morphism
`ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D` given by `algebraMap B D`. -/
noncomputable def structureHom (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] [IsTestRing B] (D : TestRingOver.{v} B) :
    ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D :=
  ObjectProperty.homMk <| CommAlgCat.ofHom
    (X := CommAlgCat.of A B) (Y := CommAlgCat.restrictScalarsObj (algebraMap A B) D.obj)
    { toRingHom := algebraMap B D.obj, commutes' := fun _ ↦ rfl }

/-- `structureHom` is natural in `D : TestRingOver B`. -/
theorem structureHom_comp {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    {D D' : TestRingOver.{v} B} (g : D ⟶ D') :
    structureHom A B D ≫ (restrictScalars (algebraMap A B)).map g = structureHom A B D' := by
  ext x; exact g.hom.hom.commutes x

/-- Universal property of restriction of scalars at `y : ofAlg A B ⟶ C` in `TestRingOver A`: `y`
equips `C` with a `B`-algebra structure giving `C' : TestRingOver B` and an isomorphism
`e : C ≅ (restrictScalars (algebraMap A B)).obj C'` such that `y ≫ e.hom = structureHom A B C'`,
and any `g : C ⟶ (restrictScalars (algebraMap A B)).obj D` with `y ≫ g = structureHom A B D`
factors uniquely through `e.hom`. -/
theorem exists_universal_restrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) :
    ∃ (C' : TestRingOver.{v} B) (e : C ≅ (restrictScalars (algebraMap A B)).obj C'),
      y ≫ e.hom = structureHom A B C' ∧
      ∀ (D : TestRingOver.{v} B) (g : C ⟶ (restrictScalars (algebraMap A B)).obj D),
        y ≫ g = structureHom A B D →
        ∃! g' : C' ⟶ D, e.hom ≫ (restrictScalars (algebraMap A B)).map g' = g := by
  let _ : Algebra B C.obj := y.hom.hom.toRingHom.toAlgebra
  let C' : TestRingOver.{v} B :=
    ⟨CommAlgCat.of B C.obj, (CommAlgCat.isTestRing_iff B _).mpr C.property⟩
  let e : C ≅ (restrictScalars (algebraMap A B)).obj C' :=
    { hom := ObjectProperty.homMk <|
        @CommAlgCat.ofHom A _ C.obj C'.obj _ C.obj.algebra _
          (Algebra.compHom C'.obj (algebraMap A B))
          (@AlgHom.mk A C.obj C'.obj _ _ _ C.obj.algebra (Algebra.compHom C'.obj (algebraMap A B))
            (RingHom.id C.obj) (fun r ↦ (y.hom.hom.commutes r).symm) fun r x ↦ by
              rw [@Algebra.smul_def _ _ _ _ C.obj.algebra,
                @Algebra.smul_def _ _ _ _ (Algebra.compHom C'.obj (algebraMap A B))]
              exact congrArg (· * x) (y.hom.hom.commutes r).symm)
      inv := ObjectProperty.homMk <|
        @CommAlgCat.ofHom A _ C'.obj C.obj _
          (Algebra.compHom C'.obj (algebraMap A B)) _ C.obj.algebra
          (@AlgHom.mk A C'.obj C.obj _ _ _ (Algebra.compHom C'.obj (algebraMap A B)) C.obj.algebra
            (RingHom.id C.obj) (fun r ↦ y.hom.hom.commutes r) fun r x ↦ by
              rw [@Algebra.smul_def _ _ _ _ (Algebra.compHom C'.obj (algebraMap A B)),
                @Algebra.smul_def _ _ _ _ C.obj.algebra]
              exact congrArg (· * x) (y.hom.hom.commutes r))
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }
  refine ⟨C', e, by ext; rfl, fun D g hg ↦ ?_⟩
  refine ⟨ObjectProperty.homMk <| CommAlgCat.ofHom
      { toRingHom := g.hom.hom.toRingHom
        commutes' := fun b ↦ by
          simpa [structureHom, RingHom.algebraMap_toAlgebra] using
            congrArg (fun φ ↦ φ.hom.hom b) hg },
    by ext; rfl, fun g' hg' ↦ by ext x; exact congrArg (fun φ ↦ φ.hom.hom x) hg'⟩

end TestRingOver

end TauCeti
