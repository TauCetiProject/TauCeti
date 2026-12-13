/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.ULift
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Category.Cat

/-!
# Universe-lifting strict pseudofunctor on `Cat`

Assigning `ULiftHom.{v'} (ULift.{u'} C)` to each category `C` defines a strict pseudofunctor
`CategoryTheory.Cat.uliftPseudofunctor : StrictPseudofunctor Cat.{v, u} Cat.{max v v', max u u'}`.
Composing a `Cat`-valued pseudofunctor with `uliftPseudofunctor.toPseudofunctor` lifts its target
universes without changing the unit and composition comparisons on objects and morphisms beyond
applying `ULiftHom.up` and `ULift.upFunctor`.
-/

public section

universe v' u' v u

namespace CategoryTheory.Cat

open Bicategory

section

attribute [local instance] uliftCategory

/-- Universe-lifting strict pseudofunctor on `Cat`, sending `C` to
`ULiftHom.{v'} (ULift.{u'} C)`. -/
-- Exposed so `obj`, `map`, and `map₂` reduce to `ULiftHom (ULift C)` and
-- `ULiftHom.up`/`ULift.upFunctor`.
@[expose]
def uliftPseudofunctor :
    StrictPseudofunctor Cat.{v, u} Cat.{max v v', max u u'} :=
  StrictPseudofunctor.mk'
    { obj C := Cat.of (ULiftHom.{v'} (ULift.{u'} C))
      map {C D} F :=
        (ULiftHom.down ⋙ ULift.downFunctor ⋙ F.toFunctor ⋙
          ULift.upFunctor ⋙ ULiftHom.up).toCatHom
      map₂ α :=
        (Functor.whiskerLeft (ULiftHom.down ⋙ ULift.downFunctor)
          (Functor.whiskerRight α.toNatTrans
            (ULift.upFunctor ⋙ ULiftHom.up))).toCatHom₂
      map_id _ := by
        apply Cat.Hom.ext
        exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      map_comp _ _ := by
        apply Cat.Hom.ext
        exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      map₂_id _ := by
        apply Cat.Hom₂.ext
        ext
        simp
      map₂_comp _ _ := by
        apply Cat.Hom₂.ext
        ext
        simp
      map₂_whisker_left _ _ := by
        intro _ _
        apply Cat.Hom₂.ext
        ext
        simp only [NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, Functor.comp_map, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
          Cat.eqToHom_app, Cat.whiskerLeft_app]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      map₂_whisker_right _ _ := by
        apply Cat.Hom₂.ext
        ext
        simp only [NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, Functor.comp_map, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
          Cat.eqToHom_app, Cat.whiskerRight_app]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      map₂_left_unitor _ := by
        apply Cat.Hom₂.ext
        ext
        simp
      map₂_right_unitor _ := by
        apply Cat.Hom₂.ext
        ext
        simp
      map₂_associator _ _ _ := by
        apply Cat.Hom₂.ext
        ext
        simp }

@[simp]
theorem uliftPseudofunctor_obj (C : Cat.{v, u}) :
    uliftPseudofunctor.{v', u', v, u}.obj C = Cat.of (ULiftHom.{v'} (ULift.{u'} C)) := (rfl)

@[simp]
theorem uliftPseudofunctor_map_toFunctor {C D : Cat.{v, u}} (F : C ⟶ D) :
    (uliftPseudofunctor.{v', u', v, u}.map F).toFunctor =
      ULiftHom.down ⋙ ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor ⋙ ULiftHom.up := (rfl)

@[simp]
theorem uliftPseudofunctor_map₂_toNatTrans_app {C D : Cat.{v, u}} {F G : C ⟶ D} (α : F ⟶ G)
    (X : uliftPseudofunctor.{v', u', v, u}.obj C) :
    (uliftPseudofunctor.{v', u', v, u}.map₂ α).toNatTrans.app X =
      ULiftHom.up.map (ULift.upFunctor.{v, u, u'}.map
        (α.toNatTrans.app (ULift.downFunctor.obj (ULiftHom.down.{v, max u u', v'}.obj X)))) := (rfl)

section Comp

universe w₁ v₁ u₁

/-- On components, the unit comparison of a pseudofunctor composed with `uliftPseudofunctor`
lifts the original unit comparison component via `ULiftHom.up` and `ULift.upFunctor`. -/
theorem comp_uliftPseudofunctor_mapId_hom_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (P : B ⥤ᵖ Cat.{v, u}) (a : B)
    (X : (P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).obj a) :
    ((P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).mapId a).hom.toNatTrans.app X =
      ULiftHom.up.map (ULift.upFunctor.{v, u, u'}.map ((P.mapId a).hom.toNatTrans.app
        (ULift.downFunctor.obj (ULiftHom.down.{v, max u u', v'}.obj X)))) := by
  rw [Pseudofunctor.comp_mapId_hom, uliftPseudofunctor.mapId_eq_eqToIso, eqToIso.hom]
  simp only [Cat.Hom.toNatTrans_comp]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- On components, the flexible unit comparison of a pseudofunctor composed with
`uliftPseudofunctor` lifts the original flexible unit comparison component. -/
@[simp]
theorem comp_uliftPseudofunctor_mapId'_hom_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (P : B ⥤ᵖ Cat.{v, u}) {a : B} (e : a ⟶ a) (he : e = 𝟙 a)
    (X : (P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).obj a) :
    ((P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).mapId' e he).hom.toNatTrans.app X =
      ULiftHom.up.map (ULift.upFunctor.{v, u, u'}.map ((P.mapId' e he).hom.toNatTrans.app
        (ULift.downFunctor.obj (ULiftHom.down.{v, max u u', v'}.obj X)))) := by
  subst he
  rw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId]
  exact comp_uliftPseudofunctor_mapId_hom_toNatTrans_app P a X

/-- On components, the composition comparison of a pseudofunctor composed with
`uliftPseudofunctor` lifts the original composition comparison component. -/
theorem comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (P : B ⥤ᵖ Cat.{v, u}) {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (X : (P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).obj a) :
    ((P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).mapComp f g).hom.toNatTrans.app X =
      ULiftHom.up.map (ULift.upFunctor.{v, u, u'}.map ((P.mapComp f g).hom.toNatTrans.app
        (ULift.downFunctor.obj (ULiftHom.down.{v, max u u', v'}.obj X)))) := by
  rw [Pseudofunctor.comp_mapComp_hom, uliftPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
  simp only [Cat.Hom.toNatTrans_comp]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- On components, the flexible composition comparison of a pseudofunctor composed with
`uliftPseudofunctor` lifts the original flexible composition comparison component. -/
@[simp]
theorem comp_uliftPseudofunctor_mapComp'_hom_toNatTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (P : B ⥤ᵖ Cat.{v, u}) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg)
    (X : (P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).obj a) :
    ((P.comp uliftPseudofunctor.{v', u', v, u}.toPseudofunctor).mapComp' f g fg
        h).hom.toNatTrans.app X =
      ULiftHom.up.map (ULift.upFunctor.{v, u, u'}.map ((P.mapComp' f g fg h).hom.toNatTrans.app
        (ULift.downFunctor.obj (ULiftHom.down.{v, max u u', v'}.obj X)))) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app P f g X

end Comp

end

end CategoryTheory.Cat
