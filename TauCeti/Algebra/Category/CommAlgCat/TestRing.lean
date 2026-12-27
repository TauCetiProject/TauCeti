/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.Algebra.Category.Ring.TestRing

import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# The category of test algebras over a commutative ring

For a commutative ring `A`, `TauCeti.TestRingOver A` is the full subcategory of `CommAlgCat A`
whose objects are test rings (`TauCeti.IsTestRing`), defined as the inverse image of
`CommRingCat.isTestRing` along `forget₂ (CommAlgCat A) CommRingCat`. Since `forget₂` preserves
filtered colimits and `CommRingCat.isTestRing` is closed under isomorphisms and filtered colimits,
`TestRingOver A` inherits closure under isomorphisms and filtered colimits and has filtered
colimits computed in `CommAlgCat A`.

## Main definitions and results

* `CommAlgCat.isTestRing A`, `CommAlgCat.isTestRing_iff`, and `TauCeti.TestRingOver A`: the object
  property and category of test `A`-algebras, with `HasFilteredColimits` and
  `TestRingOver.toTestRingCat` (`toTestRingCat_obj_obj`, `toTestRingCat_map_hom`,
  `toTestRingCat_comp_ι`).
* `TauCeti.TestRingOver.restrictScalars`: restriction of scalars `TestRingOver B ⥤ TestRingOver A`
  along `f : A →+* B` (`restrictScalars_obj_obj`, `restrictScalars_map_hom`,
  `restrictScalars_comp_ι`).
* `TauCeti.TestRingOver.ofAlg` and `TauCeti.TestRingOver.isInitialOfSelf`: a test ring `A` is
  initial in `TestRingOver A`.
* `TauCeti.TestRingOver.structureHom`, `TauCeti.TestRingOver.structureHom_comp`,
  `TauCeti.TestRingOver.ofHom`, `TauCeti.TestRingOver.algebraMap_ofHom`,
  `TauCeti.TestRingOver.isoRestrictScalars`,
  `TauCeti.TestRingOver.hom_comp_isoRestrictScalars_hom`,
  `TauCeti.TestRingOver.liftRestrictScalars`,
  `TauCeti.TestRingOver.isoRestrictScalars_hom_comp_map_liftRestrictScalars`,
  `TauCeti.TestRingOver.liftRestrictScalars_unique`, and
  `TauCeti.TestRingOver.existsUnique_factor_restrictScalars`: the canonical `B`-algebra structure
  and universal factorization property for restriction of scalars along `algebraMap A B`.
* `TauCeti.TestRingOver.residueField`, `TauCeti.TestRingOver.toResidueField`: the residue field
  `κ(P)` at a prime `P`, as a test `A`-algebra, and the map `c ⟶ κ(P)`.
* `TauCeti.TestRingOver.locallyConstant`: the functor `c ↦ LocallyConstant (Spec c) Λ`, that is
  `CommRingCat.locallyConstantSpec Λ` on the underlying test rings, with
  `locallyConstant_map_apply` and `locallyConstant_map_toResidueField`.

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
abbrev isTestRing : ObjectProperty (CommAlgCat.{v} A) :=
  CommRingCat.isTestRing.{v}.inverseImage (forget₂ (CommAlgCat.{v} A) CommRingCat.{v})

/-- A commutative `A`-algebra satisfies `CommAlgCat.isTestRing A` iff it is a test ring. -/
theorem isTestRing_iff (B : CommAlgCat.{v} A) : isTestRing.{v} A B ↔ TauCeti.IsTestRing B :=
  CommRingCat.isTestRing_iff _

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

/-- The forgetful functor `TestRingOver A ⥤ TestRingCat`, forgetting the `A`-algebra structure. -/
-- Exposed so that `(toTestRingCat A).obj B` is definitionally the test ring underlying `B`, and
-- `toTestRingCat A ⋙ ObjectProperty.ι _` is definitionally `ObjectProperty.ι _ ⋙ forget₂ _ _`, in
-- other modules (`CategoryTheory.Functor.algPointsTestι` and
-- `CategoryTheory.Functor.hasUniversalPoints_algPoints`).
@[expose] def toTestRingCat (A : Type u) [CommRing A] : TestRingOver.{v} A ⥤ TestRingCat.{v} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v})
    fun B ↦ (CommRingCat.isTestRing_iff _).mpr ((CommAlgCat.isTestRing_iff A B.obj).mp B.property)

/-- The underlying commutative ring of `(toTestRingCat A).obj B` is `B.obj` with its `A`-algebra
structure forgotten. -/
@[simp]
theorem toTestRingCat_obj_obj (B : TestRingOver.{v} A) :
    ((toTestRingCat A).obj B).obj = (forget₂ (CommAlgCat.{v} A) CommRingCat.{v}).obj B.obj := by
  rfl

/-- The ring map underlying `(toTestRingCat A).map f` is the one underlying `f`. -/
@[simp]
theorem toTestRingCat_map_hom {B D : TestRingOver.{v} A} (f : B ⟶ D) :
    ((toTestRingCat A).map f).hom = (forget₂ (CommAlgCat.{v} A) CommRingCat.{v}).map f.hom :=
  (rfl)

/-- Composing `toTestRingCat A` with the inclusion `TestRingCat ⥤ CommRingCat` agrees with
forgetting the `A`-algebra structure along `forget₂`. -/
@[simp]
theorem toTestRingCat_comp_ι :
    toTestRingCat.{v} A ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v} := by
  rfl

/-- Restriction of scalars `TestRingOver B ⥤ TestRingOver A` along `f : A →+* B`. -/
-- Exposed so that `((restrictScalars f).obj C).obj` is definitionally
-- `CommAlgCat.restrictScalarsObj f C.obj` in public theorem statements (`restrictScalars_map_hom`,
-- `structureHom_hom_hom_apply`, `isoRestrictScalars_hom_hom_apply`,
-- `liftRestrictScalars_hom_hom_apply`).
@[expose] noncomputable def restrictScalars {B : Type w} [CommRing B] (f : A →+* B) :
    TestRingOver.{v} B ⥤ TestRingOver.{v} A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars.{v} f)
    fun C ↦ (CommAlgCat.isTestRing_iff A _).mpr ((CommAlgCat.isTestRing_iff B C.obj).mp C.property)

/-- The underlying `A`-algebra of `(restrictScalars f).obj C` is
`CommAlgCat.restrictScalarsObj f C.obj`. -/
@[simp]
theorem restrictScalars_obj_obj {B : Type w} [CommRing B] (f : A →+* B) (C : TestRingOver.{v} B) :
    ((restrictScalars f).obj C).obj = CommAlgCat.restrictScalarsObj f C.obj :=
  (rfl)

/-- The underlying `A`-algebra morphism of `(restrictScalars f).map g` is
`CommAlgCat.restrictScalarsMap f g.hom`. -/
@[simp]
theorem restrictScalars_map_hom {B : Type w} [CommRing B] (f : A →+* B)
    {C D : TestRingOver.{v} B} (g : C ⟶ D) :
    ((restrictScalars f).map g).hom = CommAlgCat.restrictScalarsMap f g.hom :=
  (rfl)

/-- Composing `restrictScalars f` with the inclusion `TestRingOver A ⥤ CommAlgCat A` agrees with
`CommAlgCat.restrictScalars f`. -/
@[simp]
theorem restrictScalars_comp_ι {B : Type w} [CommRing B] (f : A →+* B) :
    restrictScalars.{v} f ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars.{v} f :=
  (rfl)

/-- A test `A`-algebra `B` viewed as an object of `TestRingOver A`. -/
abbrev ofAlg (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsTestRing B] :
    TestRingOver.{v} A :=
  ⟨CommAlgCat.of A B, (CommAlgCat.isTestRing_iff A _).mpr inferInstance⟩

/-- A test ring `A` is initial in `TestRingOver A`: every test `A`-algebra admits a unique
morphism from `ofAlg A A`, given by its structure map. -/
noncomputable def isInitialOfSelf (A : Type u) [CommRing A] [IsTestRing A] :
    IsInitial (ofAlg A A) :=
  IsInitial.isInitialOfObj (ObjectProperty.ι _) _ (CommAlgCat.isInitialSelf (R := A))

/-- For a test `A`-algebra `B` and a test `B`-algebra `D`, the canonical morphism
`ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D` given by `algebraMap B D`. -/
noncomputable def structureHom (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] [IsTestRing B] (D : TestRingOver.{v} B) :
    ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D :=
  ObjectProperty.homMk (CommAlgCat.structureMap (S := CommAlgCat.of A B) D.obj)

/-- Applying `structureHom A B D` to `b : B` yields `algebraMap B D b`. -/
@[simp]
theorem structureHom_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (D : TestRingOver.{v} B) (b : B) :
    (structureHom A B D).hom.hom b = algebraMap B D.obj b :=
  CommAlgCat.structureMap_hom_apply (S := CommAlgCat.of A B) D.obj b

/-- `structureHom` is natural in `D : TestRingOver B`. -/
@[reassoc (attr := simp)]
theorem structureHom_comp {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    {D D' : TestRingOver.{v} B} (g : D ⟶ D') :
    structureHom A B D ≫ (restrictScalars (algebraMap A B)).map g = structureHom A B D' :=
  ObjectProperty.hom_ext _
    (CommAlgCat.structureMap_comp_restrictScalarsMap (S := CommAlgCat.of A B) g.hom)

/-- Given a morphism `y : ofAlg A B ⟶ C` in `TestRingOver A`, equip `C` with the `B`-algebra
structure induced by `y` to obtain an object of `TestRingOver B`. -/
@[expose] noncomputable def ofHom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) : TestRingOver.{v} B :=
  let _ : Algebra B C.obj := y.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of B C.obj,
    (CommAlgCat.isTestRing_iff B _).mpr ((CommAlgCat.isTestRing_iff A C.obj).mp C.property)⟩

/-- The `B`-algebra structure map of `ofHom C y` is `y.hom.hom`. -/
@[simp]
theorem algebraMap_ofHom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (b : B) :
    algebraMap B (ofHom C y).obj b = y.hom.hom b :=
  rfl

/-- The canonical isomorphism `C ≅ (restrictScalars (algebraMap A B)).obj (ofHom C y)` in
`TestRingOver A` whose underlying map is the identity on `C`. -/
noncomputable def isoRestrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) :
    C ≅ (restrictScalars (algebraMap A B)).obj (ofHom C y) :=
  ObjectProperty.isoMk _ <|
    CommAlgCat.isoRestrictScalarsObjOfHom (algebraMap A B) C.obj y.hom.hom.toRingHom
      (RingHom.ext fun r ↦ y.hom.hom.commutes r)

@[simp]
theorem isoRestrictScalars_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (c : C.obj) :
    (isoRestrictScalars C y).hom.hom.hom c = c :=
  CommAlgCat.isoRestrictScalarsObjOfHom_hom_hom_apply (algebraMap A B) C.obj
    y.hom.hom.toRingHom (RingHom.ext fun r ↦ y.hom.hom.commutes r) c

@[simp]
theorem isoRestrictScalars_inv_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (c : C.obj) :
    (isoRestrictScalars C y).inv.hom.hom c = c :=
  CommAlgCat.isoRestrictScalarsObjOfHom_inv_hom_apply (algebraMap A B) C.obj
    y.hom.hom.toRingHom (RingHom.ext fun r ↦ y.hom.hom.commutes r) c

/-- Under `isoRestrictScalars C y`, the morphism `y : ofAlg A B ⟶ C` corresponds to
`structureHom A B (ofHom C y)`. -/
@[reassoc (attr := simp)]
theorem hom_comp_isoRestrictScalars_hom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) :
    y ≫ (isoRestrictScalars C y).hom = structureHom A B (ofHom C y) := by
  ext b
  exact (isoRestrictScalars_hom_hom_apply C y _).trans
    ((algebraMap_ofHom C y b).symm.trans (structureHom_hom_hom_apply (A := A) (ofHom C y) b).symm)

/-- The canonical factoring morphism `ofHom C y ⟶ D` induced by a morphism
`g : C ⟶ (restrictScalars (algebraMap A B)).obj D` with `y ≫ g = structureHom A B D`. -/
noncomputable def liftRestrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    ofHom C y ⟶ D :=
  -- `structureHom` is defined as `homMk` of `CommAlgCat.structureMap`, which is what
  -- `homOfRestrictScalars` asks for.
  ObjectProperty.homMk <| CommAlgCat.homOfRestrictScalars (S := CommAlgCat.of A B)
    ((isoRestrictScalars C y).inv ≫ g).hom <| congrArg InducedCategory.Hom.hom <|
      show structureHom A B (ofHom C y) ≫ (isoRestrictScalars C y).inv ≫ g = structureHom A B D by
        rw [← hom_comp_isoRestrictScalars_hom, Category.assoc, Iso.hom_inv_id_assoc, hg]

/-- Evaluating `liftRestrictScalars` on an element `x` agrees with `g`. -/
@[simp]
theorem liftRestrictScalars_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D)
    (x : C.obj) :
    (liftRestrictScalars C y D g hg).hom.hom x = g.hom.hom x :=
  (CommAlgCat.homOfRestrictScalars_hom_apply (S := CommAlgCat.of A B) (T := (ofHom C y).obj)
    ((isoRestrictScalars C y).inv ≫ g).hom _ x).trans
    (congrArg g.hom.hom (isoRestrictScalars_inv_hom_apply C y x))

/-- `liftRestrictScalars` factors `g` through `(isoRestrictScalars C y).hom`. -/
@[reassoc (attr := simp)]
theorem isoRestrictScalars_hom_comp_map_liftRestrictScalars
    {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    (isoRestrictScalars C y).hom ≫
        (restrictScalars (algebraMap A B)).map (liftRestrictScalars C y D g hg) = g :=
  -- `liftRestrictScalars` is `homMk` of `CommAlgCat.homOfRestrictScalars` by definition.
  (Iso.eq_inv_comp _).1 <| ObjectProperty.hom_ext _ <|
    CommAlgCat.restrictScalarsMap_homOfRestrictScalars (S := CommAlgCat.of A B)
      (T := (ofHom C y).obj) ((isoRestrictScalars C y).inv ≫ g).hom _

/-- Uniqueness of the factoring morphism through `(isoRestrictScalars C y).hom`. -/
theorem liftRestrictScalars_unique {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D)
    (g' : ofHom C y ⟶ D)
    (hg' : (isoRestrictScalars C y).hom ≫ (restrictScalars (algebraMap A B)).map g' = g) :
    g' = liftRestrictScalars C y D g hg := by
  ext x
  let x' : C.obj := x
  have hx := congrArg (fun φ ↦ φ.hom.hom x') hg'
  rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
    isoRestrictScalars_hom_hom_apply] at hx
  exact (CommAlgCat.restrictScalarsMap_hom_apply (algebraMap A B) g'.hom x).symm.trans
    (hx.trans (liftRestrictScalars_hom_hom_apply C y D g hg x).symm)

/-- Universal property of restriction of scalars at `y : ofAlg A B ⟶ C` in `TestRingOver A`: any
morphism `g : C ⟶ (restrictScalars (algebraMap A B)).obj D` with `y ≫ g = structureHom A B D`
factors uniquely through `(isoRestrictScalars C y).hom` via a morphism `ofHom C y ⟶ D`. -/
theorem existsUnique_factor_restrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    ∃! g' : ofHom C y ⟶ D,
      (isoRestrictScalars C y).hom ≫ (restrictScalars (algebraMap A B)).map g' = g :=
  ⟨liftRestrictScalars C y D g hg, isoRestrictScalars_hom_comp_map_liftRestrictScalars C y D g hg,
    fun g' hg' ↦ liftRestrictScalars_unique C y D g hg g' hg'⟩

/-- The residue field `κ(P)` of a prime `P` of a test `A`-algebra `c`, as a test `A`-algebra: it
is algebraically closed. -/
noncomputable abbrev residueField (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    TestRingOver.{v} A :=
  ofAlg A P.asIdeal.ResidueField

/-- The map `c ⟶ κ(P)` from a test `A`-algebra to the residue field at a prime `P`. -/
noncomputable def toResidueField (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    c ⟶ residueField c P :=
  ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom A c.obj P.asIdeal.ResidueField))

/-- The underlying ring map of `toResidueField c P` is `algebraMap c κ(P)`. -/
theorem toResidueField_hom_toRingHom (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    (toResidueField c P).hom.hom.toRingHom = algebraMap c.obj P.asIdeal.ResidueField :=
  (rfl)

/-- The functor `c ↦ LocallyConstant (Spec c) Λ` on test `A`-algebras, acting on maps by
pull-back along the induced map of prime spectra: `CommRingCat.locallyConstantSpec Λ` on the
underlying test rings. -/
-- Reducible so that its values are seen as `LocallyConstant (PrimeSpectrum c.obj) Λ`.
abbrev locallyConstant (Λ : Type w) [AddCommGroup Λ] :
    TestRingOver.{v} A ⥤ AddCommGrpCat.{max v w} :=
  ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v} ⋙
    CommRingCat.locallyConstantSpec Λ

/-- The value of `(locallyConstant Λ).map f s` at a prime `P` is the value of `s` at the
pull-back of `P`. -/
theorem locallyConstant_map_apply (Λ : Type w) [AddCommGroup Λ] {c d : TestRingOver.{v} A}
    (f : c ⟶ d) (s : LocallyConstant (PrimeSpectrum c.obj) Λ) (P : PrimeSpectrum d.obj) :
    DFunLike.coe (F := LocallyConstant (PrimeSpectrum d.obj) Λ) ((locallyConstant Λ).map f s) P =
      s (PrimeSpectrum.comap f.hom.hom.toRingHom P) :=
  rfl

/-- Restricting a locally constant function on `Spec c` to `κ(P)` gives the constant function
with its value at `P`. -/
theorem locallyConstant_map_toResidueField (Λ : Type w) [AddCommGroup Λ]
    (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj)
    (s : LocallyConstant (PrimeSpectrum c.obj) Λ) :
    ((locallyConstant Λ).map (toResidueField c P) s :
      LocallyConstant (PrimeSpectrum P.asIdeal.ResidueField) Λ) =
        LocallyConstant.const _ (s P) := by
  refine LocallyConstant.ext fun Q ↦ ?_
  rw [locallyConstant_map_apply, toResidueField_hom_toRingHom, LocallyConstant.coe_const]
  exact congrArg s ((PrimeSpectrum.residueField_comap P).subset ⟨Q, rfl⟩)

end TestRingOver

end TauCeti
