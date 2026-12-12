/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Limits
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# Transporting categories of internal actions

A lax monoidal functor acts on modules over a fixed monoid, over the given functor
on the underlying categories. Limit preservation lifts along this construction.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj Limits
open scoped CategoryTheory.Obj

universe v₁ v₂ v₃ u₁ u₂ u₃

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

/-- The transported module structure is the image action preceded by the tensorator. -/
theorem mapMod_obj_smul (X : Mod C M) :
    ((F.mapMod M).obj X).mod.smul = LaxMonoidal.μ F M X.X ≫ F.map X.mod.smul :=
  F.modObjObj_smul M X.X

/-- Transport acts on the underlying morphism by the given functor. -/
@[simp]
lemma mapMod_map_hom {X Y : Mod C M} (f : X ⟶ Y) :
    ((F.mapMod M).map f).hom = F.map f.hom := rfl

/-- Limits preserved by the given functor are also preserved on modules. -/
instance mapMod_preservesLimitsOfSize
    [PreservesLimitsOfSize.{v₃, u₃} F] :
    PreservesLimitsOfSize.{v₃, u₃} (F.mapMod M) where
  preservesLimitsOfShape :=
    have : PreservesLimitsOfSize.{v₃, u₃} (Mod.forget (D := C) M) :=
      (TauCeti.freeModAdjunction M).rightAdjoint_preservesLimits
    { preservesLimit := fun {_} ↦
        { preserves := fun c ↦
            ⟨Mod.isLimitOfForget _ _
              (isLimitOfPreserves F (isLimitOfPreserves (Mod.forget M) c))⟩ } }

variable {M} {N : C} [MonObj N] (f : M ⟶ N) [IsMonHom f]

/-- Restricting scalars and transporting modules commute, by naturality of the tensorator. -/
def comapMapModIso :
    Mod.comap f ⋙ F.mapMod M ≅ F.mapMod N ⋙ Mod.comap (F.map f) :=
  NatIso.ofComponents (fun X ↦
    Mod.isoOfSmulEq ((F.mapMod M).obj ((Mod.comap f).obj X)).mod
      ((Mod.comap (F.map f)).obj ((F.mapMod N).obj X)).mod (by
        erw [mapMod_obj_smul, Mod.comap_obj_smul, Mod.comap_obj_smul, mapMod_obj_smul]
        erw [F.map_comp]
        exact (LaxMonoidal.μ_natural_left_assoc F f X.X (F.map X.mod.smul)).symm)) (by
      intro X Y g
      apply Mod.hom_ext
      erw [Mod.comp_hom', Mod.comp_hom', Mod.isoOfSmulEq_hom_hom, Mod.isoOfSmulEq_hom_hom]
      erw [Category.comp_id, Category.id_comp]
      rfl)

/-- The comparison has identity components on the underlying objects. -/
@[simp]
lemma comapMapModIso_hom_app_hom (X : Mod C N) :
    ((F.comapMapModIso f).hom.app X).hom = 𝟙 (F.obj X.X) := by
  unfold comapMapModIso
  erw [@NatIso.ofComponents_hom_app, Mod.isoOfSmulEq_hom_hom]
  rfl

end CategoryTheory.Functor
