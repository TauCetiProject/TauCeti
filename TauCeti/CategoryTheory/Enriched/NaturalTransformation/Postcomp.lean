/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation
import Mathlib.Tactic.ApplyFun

/-!
# Postcomposition of graded natural transformations

The enriched functor composition axioms transport the entire hom-object
naturality equation at every central grading object. The identity, composition,
and forgetful laws then specialize the construction to the monoidal unit.
-/

public section

open CategoryTheory MonoidalCategory

universe v w u₁ u₂ u₃

namespace CategoryTheory.GradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Postcompose a graded natural transformation by an enriched functor. -/
noncomputable def whiskerRight
    {A : Center V} {F G : EnrichedFunctor V C D} (α : GradedNatTrans A F G)
    (J : EnrichedFunctor V D E) :
    GradedNatTrans A (F.comp V J) (G.comp V J) where
  app X := α.app X ≫ J.map (F.obj X) (G.obj X)
  naturality X Y := by
    have h := congrArg (fun f => f ≫ J.map (F.obj X) (G.obj Y)) (α.naturality X Y)
    dsimp [EnrichedFunctor.comp]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]
    rw [← J.map_comp, ← J.map_comp]
    simpa only [Category.assoc] using h

/-- Postcomposition maps the unit-shaped component by the enriched hom map. -/
@[simp]
theorem whiskerRight_app
    {A : Center V} {F G : EnrichedFunctor V C D} (α : GradedNatTrans A F G)
    (J : EnrichedFunctor V D E) (X : C) :
    (whiskerRight α J).app X = α.app X ≫ J.map (F.obj X) (G.obj X) := by
  unfold whiskerRight
  rfl

end CategoryTheory.GradedNatTrans

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Postcomposition preserves the identity whole unit-graded transformation. -/
@[simp]
theorem unitGradedWhiskerRight_id
    (F : EnrichedFunctor V C D) (J : EnrichedFunctor V D E) :
    GradedNatTrans.whiskerRight (TauCeti.UnitGradedNatTrans.id F) J =
      TauCeti.UnitGradedNatTrans.id (F.comp V J) := by
  apply GradedNatTrans.ext
  funext X
  rw [GradedNatTrans.whiskerRight_app, TauCeti.UnitGradedNatTrans.id_app,
    TauCeti.UnitGradedNatTrans.id_app]
  dsimp [EnrichedFunctor.comp]
  exact J.map_id (F.obj X)

end CategoryTheory.EnrichedFunctor

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Forgetting a unit-graded postcomposition agrees with ordinary right whiskering,
transported across the canonical forgetful composition isomorphisms. -/
@[simp]
theorem toOrdinary_whiskerRight
    {F G : EnrichedFunctor V C D} (α : UnitGradedNatTrans F G)
    (J : EnrichedFunctor V D E) :
    toOrdinary (GradedNatTrans.whiskerRight α J) =
      (F.forgetComp J).hom ≫ Functor.whiskerRight (toOrdinary α) J.forget ≫
        (G.forgetComp J).inv := by
  ext X
  have hL := toOrdinary_app (GradedNatTrans.whiskerRight α J)
    (ForgetEnrichment.to V X)
  simp only [GradedNatTrans.whiskerRight_app, ForgetEnrichment.of_to] at hL
  have hα := toOrdinary_app α (ForgetEnrichment.to V X)
  simp only [ForgetEnrichment.of_to] at hα
  simp only [NatTrans.comp_app, Functor.whiskerRight_app,
    EnrichedFunctor.forgetComp_hom_app, EnrichedFunctor.forgetComp_inv_app]
  erw [Category.id_comp, Category.comp_id]
  rw [EnrichedFunctor.forget_map, hα]
  erw [ForgetEnrichment.homTo_homOf]
  simp only [EnrichedFunctor.forget_obj, ForgetEnrichment.to_of]
  exact hL

/-- Postcomposition preserves vertical composition of whole transformations. -/
@[simp]
theorem whiskerRight_comp
    {F G H : EnrichedFunctor V C D}
    (α : UnitGradedNatTrans F G) (γ : UnitGradedNatTrans G H)
    (J : EnrichedFunctor V D E) :
    GradedNatTrans.whiskerRight (comp α γ) J =
      comp (GradedNatTrans.whiskerRight α J) (GradedNatTrans.whiskerRight γ J) := by
  apply GradedNatTrans.ext
  funext X
  apply_fun ForgetEnrichment.homOf (C := E) V
  · rw [comp_app_homOf]
    simp only [GradedNatTrans.whiskerRight_app]
    erw [← ForgetEnrichment.homTo_homOf V ((comp α γ).app X),
      ← ForgetEnrichment.homTo_homOf V (α.app X),
      ← ForgetEnrichment.homTo_homOf V (γ.app X)]
    erw [← EnrichedFunctor.forget_map, ← EnrichedFunctor.forget_map,
      ← EnrichedFunctor.forget_map]
    rw [comp_app_homOf]
    exact J.forget.map_comp (ForgetEnrichment.homOf V (α.app X))
      (ForgetEnrichment.homOf V (γ.app X))
  · intro a b hab
    simpa using congrArg (ForgetEnrichment.homTo V) hab

end TauCeti.UnitGradedNatTrans
