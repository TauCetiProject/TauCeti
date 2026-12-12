/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# The fibrewise core of a pseudofunctor

The core construction acts on categories, functors and invertible natural transformations.
It gives the fibrewise core pseudofunctor and its inclusion into the ambient pseudofunctor.
-/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Cat

universe u v

/-- The core construction on categories, functors and invertible natural transformations.
The object projection determines the types of the map and coherence equations. -/
@[expose, simps! obj map map₂ mapId_hom mapComp_hom]
def corePseudofunctor : Pith Cat.{v, u} ⥤ᵖ Cat.{v, u} where
  obj C := Cat.of (Core C.as)
  map F := F.of.toFunctor.core.toCatHom
  map₂ η := (Cat.Hom.toNatIso η.iso).core.hom.toCatHom₂
  mapId C := Cat.Hom.isoMk (Functor.coreId C.as)
  mapComp F G := Cat.Hom.isoMk (Functor.coreComp F.of.toFunctor G.of.toFunctor)

end CategoryTheory.Cat

namespace CategoryTheory.Pseudofunctor

universe u v u' v'

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete C ⥤ᵖ Cat.{v', u'})

/-- The pseudofunctor retaining the objects and isomorphisms in each fibre.
Its object and map projections are explicit so dependent fibre morphisms can be compared
using their underlying core objects and isomorphisms. -/
@[expose, implicit_reducible]
noncomputable def core : LocallyDiscrete C ⥤ᵖ Cat.{v', u'} :=
  letI : IsLocallyGroupoid (LocallyDiscrete C) := fun X Y ↦
    inferInstanceAs (IsGroupoid (Discrete (X.as ⟶ Y.as)))
  { (Pith.pseudofunctorToPith F).comp Cat.corePseudofunctor with
    obj X := Cat.of (Core (F.obj X))
    map f := (F.map f).toFunctor.core.toCatHom }

/-- The fibre of the core is the groupoid core of the ambient fibre. -/
@[simp]
theorem core_obj (X : LocallyDiscrete C) : F.core.obj X = Cat.of (Core (F.obj X)) := (rfl)

/-- The core acts on a base arrow by restricting the ambient functor to isomorphisms. -/
@[simp]
theorem core_map {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    F.core.map f = (F.map f).toFunctor.core.toCatHom := (rfl)

/-- On a fibre morphism, the core map applies the ambient functor to its isomorphism. -/
@[simp]
theorem core_map_iso_hom {X Y : LocallyDiscrete C} (f : X ⟶ Y) {M N : F.core.obj X}
    (φ : M ⟶ N) :
    ((F.core.map f).toFunctor.map φ).iso.hom = (F.map f).toFunctor.map φ.iso.hom := (rfl)

/-- A two-cell in the core has the underlying component of the ambient two-cell. -/
@[simp]
theorem core_map₂_app_iso_hom {X Y : LocallyDiscrete C} {f g : X ⟶ Y}
    (η : f ⟶ g) (M : F.core.obj X) :
    ((F.core.map₂ η).toNatTrans.app M).iso.hom = (F.map₂ η).toNatTrans.app M.of := (rfl)

/-- The core identity comparison retains the ambient identity comparison on morphisms. -/
@[simp]
theorem core_mapId_hom_app_iso_hom (X : LocallyDiscrete C) (M : F.core.obj X) :
    ((F.core.mapId X).hom.toNatTrans.app M).iso.hom =
      (F.mapId X).hom.toNatTrans.app M.of := by
  -- The identity comparison for the composite appends the identity component of
  -- `Functor.coreId` to the image of the ambient comparison.
  exact Category.comp_id _

/-- The core composition comparison retains the ambient comparison on morphisms. -/
@[simp]
theorem core_mapComp_hom_app_iso_hom {X Y Z : LocallyDiscrete C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : F.core.obj X) :
    ((F.core.mapComp f g).hom.toNatTrans.app M).iso.hom =
      (F.mapComp f g).hom.toNatTrans.app M.of := by
  -- The composition comparison for the composite appends the identity component of
  -- `Functor.coreComp` to the image of the ambient comparison.
  exact Category.comp_id _

private theorem whiskerRight_coreInclusion_app {X Y : LocallyDiscrete C}
    {f g : F.core.obj X ⟶ F.core.obj Y} (η : f ⟶ g) (M : F.core.obj X) :
    (η ▷ (Core.inclusion (F.obj Y)).toCatHom).toNatTrans.app M =
      (η.toNatTrans.app M).iso.hom := by
  -- Right whiskering maps the component through Core.inclusion, which takes the iso's hom.
  rfl

/-- Include the isomorphisms of each fibre into the original category. -/
@[expose]
noncomputable def coreInclusion : F.core.StrongTrans F where
  app X := (Core.inclusion (F.obj X)).toCatHom
  naturality f := Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)
  naturality_naturality := by
    intro a b f g η
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [F.core.map₂_id, F.map₂_id]
    ext x
    simp
  naturality_id := by
    intro a
    ext x
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      whiskerRight_coreInclusion_app, core_mapId_hom_app_iso_hom]
    let h := (F.mapId a).hom.toNatTrans.app x.of
    simp [Category.id_comp h, h]
  naturality_comp := by
    intro a b c f g
    ext x
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      whiskerRight_coreInclusion_app, core_mapComp_hom_app_iso_hom]
    let y := (F.map f).toFunctor.obj x.of
    let h : (F.map (f ≫ g)).toFunctor.obj x.of ⟶ (F.map g).toFunctor.obj y :=
      (F.mapComp f g).hom.toNatTrans.app x.of
    have hg := (F.map g).toFunctor.map_id y
    have hi : 𝟙 ((F.map g).toFunctor.obj ((F.core.map f).toFunctor.obj x).of) ≫
        𝟙 ((F.map g).toFunctor.obj y) = 𝟙 ((F.map g).toFunctor.obj y) :=
      Category.comp_id _
    simp [Category.id_comp h, Category.comp_id h, hg, hi, h, y]

/-- The inclusion acts fibrewise by forgetting that morphisms are isomorphisms. -/
@[simp]
theorem coreInclusion_app (X : LocallyDiscrete C) :
    F.coreInclusion.app X = (Core.inclusion (F.obj X)).toCatHom := (rfl)

/-- The naturality comparison is the core functor's comparison with inclusion. -/
@[simp]
theorem coreInclusion_naturality {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    F.coreInclusion.naturality f =
      Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor) := (rfl)

end CategoryTheory.Pseudofunctor
