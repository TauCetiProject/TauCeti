/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# The fibrewise core of a pseudofunctor

The core construction acts on categories, functors and invertible natural transformations.
It gives the fibrewise core pseudofunctor and its inclusion into the ambient pseudofunctor.
-/

public section

open CategoryTheory Bicategory

namespace TauCeti.CategoryTheory.Cat

universe u v

/-- The core construction on categories, functors and invertible natural transformations. -/
@[expose, simps! obj map map₂ mapId_hom mapId_inv mapComp_hom mapComp_inv]
def corePseudofunctor : Pith Cat.{v, u} ⥤ᵖ Cat.{v, u} where
  obj C := Cat.of (Core C.as)
  map F := F.of.toFunctor.core.toCatHom
  map₂ η := (Cat.Hom.toNatIso η.iso).core.hom.toCatHom₂
  mapId C := Cat.Hom.isoMk (Functor.coreId C.as)
  mapComp F G := Cat.Hom.isoMk (Functor.coreComp F.of.toFunctor G.of.toFunctor)

end TauCeti.CategoryTheory.Cat

namespace CategoryTheory.Pseudofunctor

universe u v w u' v'

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyGroupoid B] (F : B ⥤ᵖ Cat.{v', u'})

/-- The pseudofunctor retaining the objects and isomorphisms in each fibre.
Its fibre over `X` is `Core (F.obj X)`. Its action on a 1-cell `f` is
`(F.map f).toFunctor.core`. -/
@[expose, implicit_reducible]
noncomputable def core : B ⥤ᵖ Cat.{v', u'} :=
  { (Pith.pseudofunctorToPith F).comp TauCeti.CategoryTheory.Cat.corePseudofunctor with
    obj X := Cat.of (Core (F.obj X))
    map f := (F.map f).toFunctor.core.toCatHom }

/-- The fibre of the core is the groupoid core of the ambient fibre. -/
@[simp]
theorem core_obj (X : B) : F.core.obj X = Cat.of (Core (F.obj X)) := (rfl)

/-- Each fibre of the core pseudofunctor is a groupoid. -/
instance core_obj_isGroupoid (X : B) : IsGroupoid (F.core.obj X) :=
  inferInstanceAs (IsGroupoid (Core (F.obj X)))

/-- The core acts on a base arrow by restricting the ambient functor to isomorphisms. -/
theorem core_map {X Y : B} (f : X ⟶ Y) :
    F.core.map f = (F.map f).toFunctor.core.toCatHom := (rfl)

/-- On objects, the core map applies the ambient functor to the underlying fibre object. -/
@[simp]
theorem core_map_obj_of {X Y : B} (f : X ⟶ Y) (M : F.core.obj X) :
    ((F.core.map f).toFunctor.obj M).of = (F.map f).toFunctor.obj M.of := (rfl)

/-- On a fibre morphism, the core map applies the ambient functor to its isomorphism. -/
@[simp]
theorem core_map_iso_hom {X Y : B} (f : X ⟶ Y) {M N : F.core.obj X}
    (φ : M ⟶ N) :
    ((F.core.map f).toFunctor.map φ).iso.hom = (F.map f).toFunctor.map φ.iso.hom := (rfl)

/-- A two-cell in the core has the underlying component of the ambient two-cell. -/
@[simp]
theorem core_map₂_app_iso_hom {X Y : B} {f g : X ⟶ Y}
    (η : f ⟶ g) (M : F.core.obj X) :
    ((F.core.map₂ η).toNatTrans.app M).iso.hom = (F.map₂ η).toNatTrans.app M.of := (rfl)

/-- The core identity comparison retains the ambient identity comparison on morphisms. -/
@[simp]
theorem core_mapId_hom_app_iso_hom (X : B) (M : F.core.obj X) :
    ((F.core.mapId X).hom.toNatTrans.app M).iso.hom =
      (F.mapId X).hom.toNatTrans.app M.of := by
  -- The identity comparison for the composite appends the identity component of
  -- `Functor.coreId` to the image of the ambient comparison.
  exact Category.comp_id _

/-- The inverse core identity comparison retains the inverse ambient component. -/
@[simp]
theorem core_mapId_inv_app_iso_hom (X : B) (M : F.core.obj X) :
    ((F.core.mapId X).inv.toNatTrans.app M).iso.hom =
      (F.mapId X).inv.toNatTrans.app M.of := by
  -- The inverse composite starts with the inverse component of `Functor.coreId`.
  exact Category.id_comp _

/-- The core composition comparison retains the ambient comparison on morphisms. -/
@[simp]
theorem core_mapComp_hom_app_iso_hom {X Y Z : B}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : F.core.obj X) :
    ((F.core.mapComp f g).hom.toNatTrans.app M).iso.hom =
      (F.mapComp f g).hom.toNatTrans.app M.of := by
  -- The composition comparison for the composite appends the identity component of
  -- `Functor.coreComp` to the image of the ambient comparison.
  exact Category.comp_id _

/-- The inverse core composition comparison retains the inverse ambient component. -/
@[simp]
theorem core_mapComp_inv_app_iso_hom {X Y Z : B}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : F.core.obj X) :
    ((F.core.mapComp f g).inv.toNatTrans.app M).iso.hom =
      (F.mapComp f g).inv.toNatTrans.app M.of := by
  -- The inverse composite starts with the inverse component of `Functor.coreComp`.
  exact Category.id_comp _

private theorem whiskerRight_inclusion_app {X Y : B}
    {f g : F.core.obj X ⟶ F.core.obj Y} (η : f ⟶ g) (M : F.core.obj X) :
    (η ▷ (Core.inclusion (F.obj Y)).toCatHom).toNatTrans.app M =
      (η.toNatTrans.app M).iso.hom := by
  -- Right whiskering maps the component through Core.inclusion, which takes the iso's hom.
  rfl

private theorem coreCompInclusionIso_hom_app {X Y : B} (f : X ⟶ Y)
    (x : F.core.obj X) :
    (Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)).hom.toNatTrans.app x =
      𝟙 ((F.map f).toFunctor.obj x.of) := (rfl)

private theorem coreCompInclusionIso_inv_app {X Y : B} (f : X ⟶ Y)
    (x : F.core.obj X) :
    (Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)).inv.toNatTrans.app x =
      𝟙 ((F.map f).toFunctor.obj x.of) := (rfl)

/-- Include the isomorphisms of each fibre into the original category. -/
@[expose]
noncomputable def coreInclusion : F.core.StrongTrans F where
  app X := (Core.inclusion (F.obj X)).toCatHom
  naturality f := Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor)
  naturality_naturality := by
    intro a b f g η
    ext x
    simp only [Cat.Hom₂.comp_app, whiskerRight_inclusion_app, core_map₂_app_iso_hom,
      Cat.whiskerLeft_app, F.coreCompInclusionIso_hom_app, Functor.toCatHom_toFunctor,
      Core.inclusion_obj]
    let k := (F.map₂ η).toNatTrans.app x.of
    -- Both sides are compositions in the ambient fibre, after forgetting the core wrapper.
    change k ≫ 𝟙 _ = 𝟙 _ ≫ k
    simp
  naturality_id := by
    intro a
    ext x
    simp only [Cat.Hom₂.comp_app, whiskerRight_inclusion_app, core_mapId_hom_app_iso_hom,
      Cat.whiskerLeft_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
      Category.comp_id, F.coreCompInclusionIso_hom_app, Functor.toCatHom_toFunctor,
      Core.inclusion_obj]
    let k := (F.mapId a).hom.toNatTrans.app x.of
    -- The unit diagram is now in the ambient fibre.
    change 𝟙 _ ≫ k = k
    simp
  naturality_comp := by
    intro a b c f g
    ext x
    simp only [Cat.Hom₂.comp_app, Core.inclusion_map, core_mapComp_hom_app_iso_hom,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
      eqToHom_refl, F.coreCompInclusionIso_hom_app, Functor.toCatHom_toFunctor, Core.inclusion_obj,
      (F.map g).toFunctor.map_id ((F.map f).toFunctor.obj x.of), Category.id_comp, Category.comp_id]
    let k := (F.mapComp f g).hom.toNatTrans.app x.of
    -- The projected comparison has the same ambient source and target on both sides.
    change 𝟙 _ ≫ k = k ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- The inclusion acts fibrewise by forgetting that morphisms are isomorphisms. -/
@[simp]
theorem coreInclusion_app (X : B) :
    F.coreInclusion.app X = (Core.inclusion (F.obj X)).toCatHom := (rfl)

/-- The naturality comparison is the core functor's comparison with inclusion. -/
theorem coreInclusion_naturality {X Y : B} (f : X ⟶ Y) :
    F.coreInclusion.naturality f =
      Cat.Hom.isoMk (Functor.coreCompInclusionIso (F.map f).toFunctor) := (rfl)

/-- The core inclusion comparison is identity at each underlying fibre object. -/
@[simp]
theorem coreInclusion_naturality_hom_app {X Y : B} (f : X ⟶ Y)
    (M : F.core.obj X) :
    (F.coreInclusion.naturality f).hom.toNatTrans.app M =
      𝟙 ((F.map f).toFunctor.obj M.of) :=
  F.coreCompInclusionIso_hom_app f M

/-- The inverse comparison is identity at each underlying fibre object. -/
@[simp]
theorem coreInclusion_naturality_inv_app {X Y : B} (f : X ⟶ Y)
    (M : F.core.obj X) :
    (F.coreInclusion.naturality f).inv.toNatTrans.app M =
      𝟙 ((F.map f).toFunctor.obj M.of) :=
  F.coreCompInclusionIso_inv_app f M

end CategoryTheory.Pseudofunctor
