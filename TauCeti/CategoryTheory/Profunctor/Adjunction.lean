/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.Profunctor.Companion
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Profunctor.Bicategory

/-!
# The companion–conjoint adjunction for profunctors

With loose arrows oriented as `Profunctor C D`, `F.toProfunctor` is the companion of `F` and
`F.toProfunctorRev` is its conjoint. Their framed cells, identities, and composition comparison
are supplied by `TauCeti.CategoryTheory.Profunctor.Companion`.

This file constructs `CategoryTheory.Functor.toProfunctorAdjunction` in `ProfCat.{u, u}` and
identifies its unit and counit with horizontal composites of the framed cells. The unit is an
isomorphism exactly when `F` is fully faithful, by comparison with the underlying natural
transformation `F.profunctorUnitMap` to the restricted identity profunctor. The corresponding
criteria for that natural transformation are in `Profunctor.Framed`.

## References

* Michael Shulman, *Framed bicategories and monoidal fibrations*,
  Theory and Applications of Categories 20 (2008), 650–738.
-/

public section

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits Types Profunctor Opposite Bicategory

namespace Functor

section BicategoryAdjunction

/-- The unit 2-morphism of the adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat`. -/
def toProfunctorAdjunctionUnit {C : Type*} {D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    Profunctor.id (C := C) ⟶ F.toProfunctor.comp F.toProfunctorRev :=
  F.profunctorUnitMap ≫ (F.toProfunctorCompToProfunctorRevIso F).inv

@[simp]
lemma toProfunctorAdjunctionUnit_app_app_apply {C : Type*} {D : Type u}
    [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((F.toProfunctorAdjunctionUnit.app X).app Y f) =
      chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop)
        (F.obj X) (𝟙 (F.obj X), F.map f) := by
  dsimp only [toProfunctorAdjunctionUnit]
  exact (congrArg (((F.toProfunctorCompToProfunctorRevIso F).inv.app X).app Y)
    (F.profunctorUnitMap_app_app_apply X Y f)).trans
    (toProfunctorCompToProfunctorRevIso_inv_app_app_apply F F X Y (F.map f))

@[reassoc (attr := simp)]
lemma toProfunctorAdjunctionUnit_comp_toProfunctorCompToProfunctorRevIso_hom
    {C : Type*} {D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunctionUnit ≫ (F.toProfunctorCompToProfunctorRevIso F).hom =
      F.profunctorUnitMap := by
  dsimp only [toProfunctorAdjunctionUnit]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The counit is the horizontal composite of the companion and conjoint counit cells,
followed by the identity profunctor's left unitor and removal of the identity frames. -/
def toProfunctorAdjunctionCounit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorRev.comp F.toProfunctor ⟶ Profunctor.id (C := D) :=
  framedHComp (F := 𝟭 D) (G := F) (H := 𝟭 D)
      (𝟙 F.toProfunctorRev) (𝟙 F.toProfunctor) ≫
    whiskerLeft₂Map (Profunctor.id (C := D)).leftUnitor.hom (𝟭 D) (𝟭 D) ≫
    (Profunctor.id (C := D)).whiskerLeft₂IdIso.hom

@[simp]
lemma toProfunctorAdjunctionCounit_app_app_ι {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : D) (Y : Dᵒᵖ) (c : C) (g : F.obj c ⟶ X) (h : Y.unop ⟶ F.obj c) :
    dsimp% ((F.toProfunctorAdjunctionCounit.app X).app Y)
        (chosenCoend.ι (F.toProfunctorRev.compDiagram F.toProfunctor X Y.unop) c (g, h)) =
      h ≫ g := by
  erw [comp_app_app_apply, comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι, leftUnitor_hom_app_app_ι]
  dsimp [Profunctor.id, whiskerLeft₂IdIso, Functor.toProfunctor,
    Functor.toProfunctorRev, whiskerLeft₂]
  erw [whiskerLeft₂IdIso_hom_app_app_apply]
  -- The remaining maps are identity functions and Yoneda postcomposition.
  rfl'

private lemma toProfunctorAdjunction_left_triangle {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.leftZigzag ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
        F.toProfunctor F.toProfunctorRev
        F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit =
      (@Bicategory.leftUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
          F.toProfunctor).hom ≫
        (@Bicategory.rightUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
          F.toProfunctor).inv := by
  rw [Iso.eq_comp_inv]
  refine (leftZigzag_eq_assoc (B := ProfCat.{u, u}) (a := ProfCat.of.{u, u} C)
    (b := ProfCat.of.{u, u} D) (f := F.toProfunctor) (g := F.toProfunctorRev)
    F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit _).trans ?_
  refine comp_hom_ext fun X Y a f p ↦ ?_
  -- Expose pointwise composition: bicategory notation hides the profunctor factors from rewriting.
  change (F.toProfunctor.rightUnitor.hom.app X).app Y
      (((F.toProfunctor.whiskerLeft F.toProfunctorAdjunctionCounit).app X).app Y
        (((F.toProfunctor.associator F.toProfunctorRev F.toProfunctor).hom.app X).app Y
          (((Profunctor.whiskerRight F.toProfunctor F.toProfunctorAdjunctionUnit).app X).app Y
            (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y.unop) a (f, p))))) = _
  erw [whiskerRight_app_app_ι F.toProfunctor F.toProfunctorAdjunctionUnit X Y a f p,
    toProfunctorAdjunctionUnit_app_app_apply F X (op a) f,
    associator_hom_app_app_ι F.toProfunctor F.toProfunctorRev F.toProfunctor,
    whiskerLeft_app_app_ι F.toProfunctor F.toProfunctorAdjunctionCounit,
    toProfunctorAdjunctionCounit_app_app_ι F, rightUnitor_hom_app_app_ι F.toProfunctor,
    leftUnitor_hom_app_app_ι F.toProfunctor]
  exact Category.comp_id _

private lemma toProfunctorAdjunction_right_triangle {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.rightZigzag ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
        F.toProfunctor F.toProfunctorRev
        F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit =
      (@Bicategory.rightUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} D) (ProfCat.of.{u, u} C)
          F.toProfunctorRev).hom ≫
        (@Bicategory.leftUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} D) (ProfCat.of.{u, u} C)
          F.toProfunctorRev).inv := by
  rw [Iso.eq_comp_inv]
  refine (rightZigzag_eq_assoc (B := ProfCat.{u, u}) (a := ProfCat.of.{u, u} C)
    (b := ProfCat.of.{u, u} D) (f := F.toProfunctor) (g := F.toProfunctorRev)
    F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit _).trans ?_
  refine comp_hom_ext fun X Y c p g ↦ ?_
  -- Expose pointwise composition: bicategory notation hides the profunctor factors from rewriting.
  change (F.toProfunctorRev.leftUnitor.hom.app X).app Y
      (((Profunctor.whiskerRight F.toProfunctorRev F.toProfunctorAdjunctionCounit).app X).app Y
        (((F.toProfunctorRev.associator F.toProfunctor F.toProfunctorRev).inv.app X).app Y
          (((F.toProfunctorRev.whiskerLeft F.toProfunctorAdjunctionUnit).app X).app Y
            (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y.unop) c (p, g))))) = _
  erw [whiskerLeft_app_app_ι F.toProfunctorRev F.toProfunctorAdjunctionUnit X Y c p g,
    toProfunctorAdjunctionUnit_app_app_apply F c Y g,
    associator_inv_app_app_ι F.toProfunctorRev F.toProfunctor F.toProfunctorRev,
    whiskerRight_app_app_ι F.toProfunctorRev F.toProfunctorAdjunctionCounit,
    toProfunctorAdjunctionCounit_app_app_ι F, leftUnitor_hom_app_app_ι F.toProfunctorRev,
    rightUnitor_hom_app_app_ι F.toProfunctorRev]
  exact congrArg (fun h ↦ F.map g ≫ h) (Category.id_comp p)

/-- For any functor `F : C ⥤ D`, `F.toProfunctor` is left adjoint to `F.toProfunctorRev` in the
profunctor bicategory `ProfCat.{u, u}`, corresponding to the companion and conjoint framed
cells given by `F.profunctorUnitMap` and the typed identity transformations. -/
def toProfunctorAdjunction {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.Adjunction ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
      F.toProfunctor F.toProfunctorRev where
  unit := F.toProfunctorAdjunctionUnit
  counit := F.toProfunctorAdjunctionCounit
  left_triangle := toProfunctorAdjunction_left_triangle F
  right_triangle := toProfunctorAdjunction_right_triangle F

@[simp]
lemma toProfunctorAdjunction_unit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.unit = F.toProfunctorAdjunctionUnit := by
  dsimp only [toProfunctorAdjunction]

@[simp]
lemma toProfunctorAdjunction_counit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.counit = F.toProfunctorAdjunctionCounit := by
  dsimp only [toProfunctorAdjunction]

/-- The adjunction unit is induced by horizontal composition of the companion and conjoint
unit cells, after inserting the identity unitor and removing the identity frames. -/
lemma toProfunctorAdjunction_unit_eq_framedHComp {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.unit =
      (Profunctor.id (C := C)).leftUnitor.inv ≫
        framedHComp (P := Profunctor.id) (P' := Profunctor.id)
          (Q := F.toProfunctor) (Q' := F.toProfunctorRev)
          (F := 𝟭 C) (G := F) (H := 𝟭 C) F.profunctorUnitMap F.profunctorUnitMap ≫
        (F.toProfunctor.comp F.toProfunctorRev).whiskerLeft₂IdIso.hom := by
  rw [toProfunctorAdjunction_unit]
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro f
  have hinv : (((Profunctor.id (C := C)).leftUnitor.inv.app X).app Y) f =
      chosenCoend.ι (Profunctor.id.compDiagram Profunctor.id X Y.unop) X (𝟙 X, f) := by
    -- Mathlib's inverse-unitor component is precisely this quotient generator.
    rfl'
  -- Expose only pointwise composition; the following steps use the public generator API.
  change _ =
    (((F.toProfunctor.comp F.toProfunctorRev).whiskerLeft₂IdIso.hom.app X).app Y)
      (((framedHComp (P := Profunctor.id) (P' := Profunctor.id)
          (Q := F.toProfunctor) (Q' := F.toProfunctorRev)
          (F := 𝟭 C) (G := F) (H := 𝟭 C) F.profunctorUnitMap F.profunctorUnitMap).app X).app Y
        ((((Profunctor.id (C := C)).leftUnitor.inv.app X).app Y) f))
  erw [hinv, framedHComp_app_app_ι, whiskerLeft₂IdIso_hom_app_app_apply,
    profunctorUnitMap_app_app_apply, profunctorUnitMap_app_app_apply,
    toProfunctorAdjunctionUnit_app_app_apply]
  rw [F.map_id]
  rfl

/-- The adjunction counit is induced by horizontal composition of the companion and conjoint
counit cells, followed by the identity unitor and removal of the identity frames. -/
lemma toProfunctorAdjunction_counit_eq_framedHComp {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.counit =
      framedHComp (F := 𝟭 D) (G := F) (H := 𝟭 D)
          (𝟙 F.toProfunctorRev) (𝟙 F.toProfunctor) ≫
        whiskerLeft₂Map (Profunctor.id (C := D)).leftUnitor.hom (𝟭 D) (𝟭 D) ≫
        (Profunctor.id (C := D)).whiskerLeft₂IdIso.hom := (rfl)

end BicategoryAdjunction

section FullFaithful

/-- The unit of the profunctor adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat` is
an isomorphism if and only if `F.profunctorUnitMap` is an isomorphism. -/
theorem isIso_toProfunctorAdjunction_unit_iff_isIso_profunctorUnitMap {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    IsIso F.toProfunctorAdjunction.unit ↔ IsIso F.profunctorUnitMap := by
  rw [toProfunctorAdjunction_unit, toProfunctorAdjunctionUnit]
  exact isIso_comp_right_iff _ _

/-- The unit of the profunctor adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat` is
an isomorphism if and only if `F` admits a `Functor.FullyFaithful` witness. -/
theorem isIso_toProfunctorAdjunction_unit_iff_nonempty_fullyFaithful {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    IsIso F.toProfunctorAdjunction.unit ↔ Nonempty F.FullyFaithful :=
  (isIso_toProfunctorAdjunction_unit_iff_isIso_profunctorUnitMap F).trans
    (isIso_profunctorUnitMap_iff_nonempty_fullyFaithful F)

/-- The unit of the profunctor adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat` is
an isomorphism if and only if `F` is full and faithful. -/
theorem isIso_toProfunctorAdjunction_unit_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    IsIso F.toProfunctorAdjunction.unit ↔ F.Full ∧ F.Faithful :=
  (isIso_toProfunctorAdjunction_unit_iff_isIso_profunctorUnitMap F).trans
    (isIso_profunctorUnitMap_iff F)

end FullFaithful

end Functor

end CategoryTheory
