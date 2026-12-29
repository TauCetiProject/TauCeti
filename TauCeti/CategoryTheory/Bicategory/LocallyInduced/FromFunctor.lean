/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Basic

/-!
# Locally induced bicategories from ordinary functors

Let `B` be a strict bicategory and `F : C ⥤ B` a functor to its underlying category.
The arrows of `C`, with their existing identities and composition, supply chosen
generators for a locally induced bicategory. Its 2-morphisms are all the ambient
2-morphisms between the images of those arrows. The comparisons are the equality
isomorphisms determined by `F.map_id` and `F.map_comp`.

This specializes `TauCeti.BicategoryInductionData`. Its map to `B` is a locally
fully faithful strict 2-functor; `StrictPseudofunctor.strict_of_faithful` and the
category laws of `C` supply strictness of the source. Faithfulness of the ordinary
functor `F` is not required, and the resulting map need not be injective on objects
or 1-morphisms. When `F` is faithful the induced map is injective on each set of
1-morphisms (`inducedBicategoryStrictPseudofunctor_map_injective`). For the inclusion
of a wide subcategory it is a genuine inclusion, retaining all ambient 2-morphisms
between the selected 1-morphisms.
-/

public section

universe w v u u' v'

namespace CategoryTheory.Functor

open TauCeti

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {C : Type u'} [Category.{v'} C]

/-- Use the arrows and category operations of `C` as generators, with their images under `F`.
The equality comparisons are the ordinary functor laws. -/
@[expose]
def toBicategoryInductionData (F : C ⥤ B) :
    BicategoryInductionData B C (inferInstance : Quiver C) where
  obj := F.obj
  map := F.map
  unit := fun a => 𝟙 a
  mul := fun f g => f ≫ g
  mapUnit := fun a => eqToIso (F.map_id a)
  mapMul := fun f g => eqToIso (F.map_comp f g)

/-- The chosen object map is the original ordinary functor's object map. -/
@[simp]
theorem toBicategoryInductionData_obj (F : C ⥤ B) (a : C) :
    F.toBicategoryInductionData.obj a = F.obj a := (rfl)

/-- The chosen arrow map is the original ordinary functor's arrow map. -/
@[simp]
theorem toBicategoryInductionData_map (F : C ⥤ B) {a b : C} (f : a ⟶ b) :
    F.toBicategoryInductionData.map f = F.map f := (rfl)

/-- The chosen unit is the source category's identity. -/
@[simp]
theorem toBicategoryInductionData_unit (F : C ⥤ B) (a : C) :
    F.toBicategoryInductionData.unit a = 𝟙 a := (rfl)

/-- The chosen composition is the source category's composition. -/
@[simp]
theorem toBicategoryInductionData_mul (F : C ⥤ B) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    F.toBicategoryInductionData.mul f g = f ≫ g := (rfl)

/-- The unit comparison is the ordinary functor's identity equality transport. -/
@[simp]
theorem toBicategoryInductionData_mapUnit (F : C ⥤ B) (a : C) :
    F.toBicategoryInductionData.mapUnit a = eqToIso (F.map_id a) := (rfl)

/-- The composition comparison is the ordinary functor's composition equality transport. -/
@[simp]
theorem toBicategoryInductionData_mapMul (F : C ⥤ B) {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) :
    F.toBicategoryInductionData.mapMul f g = eqToIso (F.map_comp f g) := (rfl)

/-- The locally fully faithful strict 2-functor to the ambient bicategory.
It need not be injective on objects or 1-morphisms. -/
def inducedBicategoryStrictPseudofunctor (F : C ⥤ B) :
    StrictPseudofunctor F.toBicategoryInductionData.Obj B where
  toPseudofunctor := F.toBicategoryInductionData.inclusion
  map_id := fun a => F.map_id a.obj
  map_comp := fun f g => F.map_comp f g
  mapId_eq_eqToIso := fun _ => rfl
  mapComp_eq_eqToIso := fun _ _ => rfl

/-- The strict bundle retains the canonical locally induced pseudofunctor. -/
@[simp]
theorem inducedBicategoryStrictPseudofunctor_toPseudofunctor (F : C ⥤ B) :
    F.inducedBicategoryStrictPseudofunctor.toPseudofunctor =
      F.toBicategoryInductionData.inclusion := (rfl)

/-- A faithful ordinary functor induces a strict 2-functor that is injective on each set of
1-morphisms: those 1-morphisms are the arrows of `C`, and the induced map is `F.map`. -/
theorem inducedBicategoryStrictPseudofunctor_map_injective (F : C ⥤ B) [F.Faithful]
    (a b : F.toBicategoryInductionData.Obj) :
    Function.Injective (F.inducedBicategoryStrictPseudofunctor.map : (a ⟶ b) → _) :=
  fun _ _ h ↦ F.map_injective h

/-- The strict induced functor is full on each hom-category. -/
instance instFullInducedBicategoryStrictPseudofunctorMapFunctor (F : C ⥤ B)
    (a b : F.toBicategoryInductionData.Obj) :
    (F.inducedBicategoryStrictPseudofunctor.mapFunctor a b).Full := by
  rw [inducedBicategoryStrictPseudofunctor_toPseudofunctor]
  infer_instance

/-- The strict induced functor is faithful on each hom-category. -/
instance instFaithfulInducedBicategoryStrictPseudofunctorMapFunctor (F : C ⥤ B)
    (a b : F.toBicategoryInductionData.Obj) :
    (F.inducedBicategoryStrictPseudofunctor.mapFunctor a b).Faithful := by
  rw [inducedBicategoryStrictPseudofunctor_toPseudofunctor]
  infer_instance

/-- The locally induced bicategory is strict: its 1-morphism identities and composition
come from `C`, and its associators and unitors are equality transports. -/
instance instStrictInducedBicategory (F : C ⥤ B) :
    Bicategory.Strict F.toBicategoryInductionData.Obj := by
  let E := F.inducedBicategoryStrictPseudofunctor
  let (a b : F.toBicategoryInductionData.Obj) : (E.mapFunctor a b).Faithful := by
    -- Use the public local-faithfulness instance of the opaque strict bundle.
    infer_instance
  apply E.strict_of_faithful
  · intro a b f
    simp only [BicategoryInductionData.id_eq, BicategoryInductionData.comp_eq,
      toBicategoryInductionData_unit, toBicategoryInductionData_mul]
    -- InducedCategory wraps the hom-category; its objects are exactly the arrows of C.
    exact Category.id_comp (obj := C) f
  · intro a b f
    simp only [BicategoryInductionData.id_eq, BicategoryInductionData.comp_eq,
      toBicategoryInductionData_unit, toBicategoryInductionData_mul]
    exact Category.comp_id (obj := C) f
  · intro a b c d f g h
    simp only [BicategoryInductionData.comp_eq, toBicategoryInductionData_mul]
    exact Category.assoc (obj := C) f g h

end CategoryTheory.Functor
