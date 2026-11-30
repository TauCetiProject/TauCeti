/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Underlying presheaves of modules

The underlying presheaf of a module over a preadditive category takes the underlying set
at each object. This construction preserves small filtered colimits, reflects isomorphisms,
and is full on maps out of representables by the Yoneda lemma.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Forget the additive group structure at each object of a module. -/
abbrev toPresheaf : ModCat.{w} C ⥤ Cᵒᵖ ⥤ Type w :=
  (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙
    (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{w} (Type w)).obj (forget AddCommGrpCat.{w})

instance : PreservesFilteredColimitsOfSize.{w, w} (toPresheaf.{w} C) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- The underlying presheaf of a representable module is the ordinary representable presheaf. -/
@[simp]
theorem yoneda_comp_toPresheaf :
    yoneda C ⋙ toPresheaf.{v} C = CategoryTheory.yoneda := by
  rw [← Functor.assoc]
  exact whiskering_preadditiveYoneda

variable {C}

/-- Every map of underlying presheaves out of a representable lifts to a module morphism. -/
theorem toPresheaf_map_surjective_yoneda (X : C) (M : ModCat.{v} C) :
    Function.Surjective ((toPresheaf C).map :
      ((yoneda C).obj X ⟶ M) → _) := by
  intro f
  have h (g : (yoneda C).obj X ⟶ M) :
      yonedaEquiv ((toPresheaf C).map g) = yonedaHomEquiv g :=
    (yonedaEquiv_apply (X := X) ((toPresheaf C).map g)).trans (yonedaHomEquiv_apply g).symm
  exact ⟨_, yonedaEquiv.injective ((h _).trans (yonedaHomEquiv.apply_symm_apply (yonedaEquiv f)))⟩

/-- Every presheaf map out of the underlying presheaf of a small filtered colimit of
representables lifts to a module morphism. -/
theorem toPresheaf_map_surjective_colimit_yoneda {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ C) (M : ModCat.{v} C) :
    Function.Surjective ((toPresheaf C).map : (colimit (D ⋙ yoneda C) ⟶ M) → _) := by
  intro f
  let T := toPresheaf C
  let c := colimit.cocone (D ⋙ yoneda C)
  have hc := isColimitOfPreserves T (colimit.isColimit (D ⋙ yoneda C))
  choose g hg using fun j ↦ toPresheaf_map_surjective_yoneda (D.obj j) M (T.map (c.ι.app j) ≫ f)
  let s : Cocone (D ⋙ yoneda C) := Cocone.mk M
    { app := g
      naturality i j a := by
        apply T.map_injective
        simp only [Functor.const_obj_map, Functor.map_comp]
        rw [hg j, hg i]
        exact (T.mapCocone c).w_assoc a f }
  refine ⟨(colimit.isColimit _).desc s, hc.hom_ext fun j ↦ ?_⟩
  rw [Functor.mapCocone_ι_app, ← Functor.map_comp, (colimit.isColimit _).fac s j]
  exact hg j

end TauCeti.ModCat
