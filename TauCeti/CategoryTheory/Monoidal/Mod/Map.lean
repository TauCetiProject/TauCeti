/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-!
# Transporting categories of internal actions

A lax monoidal functor acts on modules over a fixed monoid, over the given functor
on the underlying categories. The functor bundles `Functor.modObjObj` on
objects and `Functor.modObjObj_isModHom` on morphisms. The tensorator's naturality identifies
the two orders of transport and restriction of scalars.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)
  [F.LaxMonoidal] (M : C) [MonObj M]

/-- Apply a lax monoidal functor to modules over a fixed monoid. -/
abbrev mapMod : Mod C M ⥤ Mod D (F.obj M) where
  obj X := { X := F.obj X.X, mod := F.modObjObj M X.X }
  map f := { hom := F.map f.hom, isModHom := F.modObjObj_isModHom M f.hom }
  map_id X := Mod.hom_ext _ _ (F.map_id X.X)
  map_comp f g := Mod.hom_ext _ _ (F.map_comp f.hom g.hom)

/-- Transport of actions lies over the original functor on the underlying categories. -/
theorem mapMod_comp_forget :
    F.mapMod M ⋙ Mod.forget _ = Mod.forget M ⋙ F := rfl

/-- Transport acts on the underlying morphism by the given functor. -/
@[simp]
lemma mapMod_map_hom {X Y : Mod C M} (f : X ⟶ Y) :
    ((F.mapMod M).map f).hom = F.map f.hom := rfl

/-- The transported action is the tensorator followed by the image of the action. -/
lemma mapMod_obj_smul (X : Mod C M) :
    ((F.mapMod M).obj X).mod.smul = LaxMonoidal.μ F M X.X ≫ F.map X.mod.smul :=
  F.modObjObj_smul M X.X

variable {M} {N : C} [MonObj N] (f : M ⟶ N) [IsMonHom f]

/-- Restricting scalars and transporting modules commute, by naturality of the tensorator. -/
def comapMapModIso :
    Mod.comap f ⋙ F.mapMod M ≅ F.mapMod N ⋙ Mod.comap (F.map f) :=
  let e (X : Mod C N) :
      (Mod.comap f ⋙ F.mapMod M).obj X ≅ (F.mapMod N ⋙ Mod.comap (F.map f)).obj X :=
    Mod.isoOfSmulEq ((F.mapMod M).obj ((Mod.comap f).obj X)).mod
      ((Mod.comap (F.map f)).obj ((F.mapMod N).obj X)).mod (by
        -- Both restricted modules have the original underlying objects,
        -- so the component equations apply after reducing those projections.
        erw [Mod.comap_obj_smul (F.map f)]
        simp only [mapMod_obj_smul, Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
        erw [F.map_comp]
        exact (LaxMonoidal.μ_natural_left_assoc F f X.X (F.map X.mod.smul)).symm)
  have he (X : Mod C N) : (e X).hom.hom = 𝟙 (F.obj X.X) :=
    Mod.isoOfSmulEq_hom_hom _ _ _
  NatIso.ofComponents e (by
    intro X Y g
    apply Mod.hom_ext
    simp only [Mod.comp_hom', he]
    exact (Category.comp_id (F.map g.hom)).trans (Category.id_comp _).symm)

/-- The comparison has identity components on the underlying objects. -/
@[simp]
lemma comapMapModIso_hom_app_hom (X : Mod C N) :
    ((F.comapMapModIso f).hom.app X).hom = 𝟙 (F.obj X.X) := by
  unfold comapMapModIso
  erw [@NatIso.ofComponents_hom_app, Mod.isoOfSmulEq_hom_hom]
  rfl

end CategoryTheory.Functor
