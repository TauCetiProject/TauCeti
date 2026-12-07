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

The resulting inclusion is a strict 2-functor. Its local faithfulness and the
category laws on `C` reflect strictness from `B`. Faithfulness of the ordinary
functor `F` is not required. In particular, the construction can be applied to
the inclusion of a wide subcategory to retain all ambient 2-morphisms between
the selected 1-morphisms.
-/

public section

universe w v u u' v'

namespace TauCeti.BicategoryInductionData

open CategoryTheory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {C : Type u'} [Category.{v'} C]

/-- Use the arrows and category operations of `C` as generators, with their images under `F`.
The equality comparisons are the ordinary functor laws. -/
@[expose]
def ofFunctor (F : C ⥤ B) : BicategoryInductionData B C (inferInstance : Quiver C) where
  obj := F.obj
  map := F.map
  unit := fun a => 𝟙 a
  mul := fun f g => f ≫ g
  mapUnit := fun a => eqToIso (F.map_id a)
  mapMul := fun f g => eqToIso (F.map_comp f g)

/-- The inclusion of the induced bicategory is strict, with its given equality comparisons. -/
@[expose]
def ofFunctorInclusion (F : C ⥤ B) : StrictPseudofunctor (ofFunctor F).Obj B where
  toPseudofunctor := (ofFunctor F).inclusion
  map_id := fun a => F.map_id a.obj
  map_comp := fun f g => F.map_comp f g
  mapId_eq_eqToIso := fun _ => rfl
  mapComp_eq_eqToIso := fun _ _ => rfl

/-- The locally induced bicategory is strict because its generator operations are those of `C`
and its locally faithful inclusion has equality comparisons into the strict bicategory `B`. -/
instance ofFunctor_strict (F : C ⥤ B) : Bicategory.Strict (ofFunctor F).Obj := by
  let E := ofFunctorInclusion F
  let (a b : (ofFunctor F).Obj) : (E.mapFunctor a b).Faithful :=
    inferInstanceAs (((ofFunctor F).inclusion.mapFunctor a b).Faithful)
  apply E.strict_of_faithful
  · intro a b f
    exact Category.id_comp (obj := C) f
  · intro a b f
    exact Category.comp_id (obj := C) f
  · intro a b c d f g h
    exact Category.assoc (obj := C) f g h

end TauCeti.BicategoryInductionData
