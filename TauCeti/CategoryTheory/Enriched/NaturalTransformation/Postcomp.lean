/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation.Composition
public import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Postcomposition of graded natural transformations

Right whiskering postcomposes a graded natural transformation by an enriched functor,
with the same central grading object. This module gives its component formula and
unit-graded identity, composition, and forgetful compatibility laws. These operations
make extension along enriched functors act on graded transformations.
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
    dsimp [EnrichedFunctor.comp]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]
    rw [← J.map_comp, ← J.map_comp]
    exact α.naturality_assoc X Y (J.map (F.obj X) (G.obj Y))

/-- Postcomposition maps the graded component by the enriched hom map. -/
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

omit [BraidedCategory V] in
/-- The forgetful functor maps an underlying enriched morphism by the enriched hom map. -/
private theorem forget_map_homOf (J : EnrichedFunctor V D E) {X Y : D}
    (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    J.forget.map (ForgetEnrichment.homOf V f) =
      ForgetEnrichment.homOf V (f ≫ J.map X Y) := by
  simp only [EnrichedFunctor.forget_map, ForgetEnrichment.to_of,
    ForgetEnrichment.homTo_homOf]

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

/-- Forgetting unit-graded postcomposition agrees with Mathlib's enriched right whiskering. -/
@[simp]
theorem toOrdinary_whiskerRight
    {F G : EnrichedFunctor V C D} (α : UnitGradedNatTrans F G)
    (J : EnrichedFunctor V D E) :
    toOrdinary (GradedNatTrans.whiskerRight α J) =
      (EnrichedCat.whiskerRight ⟨toOrdinary α⟩ J).out := by
  ext X
  simp only [toOrdinary_app', GradedNatTrans.whiskerRight_app,
    EnrichedCat.whiskerRight_out_app]
  -- Composite object projections are J.obj (F.obj (to V X)) and J.obj (G.obj (to V X));
  -- forget wraps them in of, and to_of identifies the argument of the ordinary map.
  change ForgetEnrichment.homOf V
      (α.app (ForgetEnrichment.to V X) ≫
        J.map (F.obj (ForgetEnrichment.to V X)) (G.obj (ForgetEnrichment.to V X))) =
    J.forget.map (ForgetEnrichment.homOf V (α.app (ForgetEnrichment.to V X)))
  exact (EnrichedFunctor.forget_map_homOf J _).symm

/-- Postcomposition preserves vertical composition of whole transformations. -/
@[simp]
theorem whiskerRight_comp
    {F G H : EnrichedFunctor V C D}
    (α : UnitGradedNatTrans F G) (γ : UnitGradedNatTrans G H)
    (J : EnrichedFunctor V D E) :
    GradedNatTrans.whiskerRight (comp α γ) J =
      comp (GradedNatTrans.whiskerRight α J) (GradedNatTrans.whiskerRight γ J) := by
  apply toOrdinary_injective
  rw [toOrdinary_whiskerRight, toOrdinary_comp, toOrdinary_comp,
    toOrdinary_whiskerRight, toOrdinary_whiskerRight]
  exact congrArg EnrichedNatTrans.out
    (EnrichedCat.comp_whiskerRight ⟨toOrdinary α⟩ ⟨toOrdinary γ⟩ J)

end TauCeti.UnitGradedNatTrans
