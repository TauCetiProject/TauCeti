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
@[expose, simps obj_X map_hom]
def mapMod : Mod C M ⥤ Mod D (F.obj M) where
  obj X := { X := F.obj X.X, mod := F.modObjObj M X.X }
  map f := { hom := F.map f.hom, isModHom := F.modObjObj_isModHom M f.hom }
  map_id X := Mod.hom_ext _ _ (F.map_id X.X)
  map_comp f g := Mod.hom_ext _ _ (F.map_comp f.hom g.hom)

/-- The transported module acts through the tensorator. -/
@[simp]
lemma mapMod_obj_smul (X : Mod C M) :
    ((F.mapMod M).obj X).mod.smul = LaxMonoidal.μ F M X.X ≫ F.map X.mod.smul := by
  exact F.modObjObj_smul M X.X

/-- Transport of actions lies over the original functor on the underlying categories. -/
theorem mapMod_comp_forget :
    F.mapMod M ⋙ Mod.forget _ = Mod.forget M ⋙ F := by rfl

variable {M} {N : C} [MonObj N] (f : M ⟶ N) [IsMonHom f]

/-- Restricting scalars and transporting modules commute. -/
def comapMapModIso :
    Mod.comap f ⋙ F.mapMod M ≅ F.mapMod N ⋙ Mod.comap (F.map f) :=
  let e (X : Mod C N) :
      (Mod.comap f ⋙ F.mapMod M).obj X ≅ (F.mapMod N ⋙ Mod.comap (F.map f)).obj X :=
    Mod.isoOfSmulEq ((F.mapMod M).obj ((Mod.comap f).obj X)).mod
      ((Mod.comap (F.map f)).obj ((F.mapMod N).obj X)).mod (by
        -- Restriction and transport preserve the carrier definitionally. The two
        -- occurrences have different bundled projections, so rw cannot match them.
        erw [mapMod_obj_smul, Mod.comap_obj_smul (F.map f), mapMod_obj_smul]
        simp only [Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
        erw [F.map_comp]
        exact (LaxMonoidal.μ_natural_left_assoc F f X.X (F.map X.mod.smul)).symm)
  have he (X : Mod C N) : (e X).hom.hom = 𝟙 (F.obj X.X) :=
    Mod.isoOfSmulEq_hom_hom _ _ _
  Mod.natIsoOfComponents e (by
    intro X Y g
    rw [he, he]
    exact (Category.comp_id (F.map g.hom)).trans (Category.id_comp _).symm)

/-- The comparison has identity components on the underlying objects. -/
@[simp]
lemma comapMapModIso_hom_app_hom (X : Mod C N) :
    ((F.comapMapModIso f).hom.app X).hom = 𝟙 (F.obj X.X) := by
  unfold comapMapModIso
  -- The composite functors have definitionally equal underlying objects.
  erw [Mod.natIsoOfComponents_hom_app_hom]
  exact Mod.isoOfSmulEq_hom_hom _ _ _

end CategoryTheory.Functor
