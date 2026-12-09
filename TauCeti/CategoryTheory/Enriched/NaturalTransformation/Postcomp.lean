/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Postcomposition of whole unit-graded natural transformations

The enriched functor composition axioms transport the entire hom-object
naturality equation. Ordinary components are used only through the existing
unit-graded bridge and the canonical forgetful category.
-/

public section

open CategoryTheory MonoidalCategory

universe v w u₁ u₂ u₃

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Postcompose a whole unit-graded natural transformation by an enriched functor. -/
noncomputable def whiskerRight
    {F G : EnrichedFunctor V C D} (α : UnitGradedNatTrans F G)
    (J : EnrichedFunctor V D E) :
    UnitGradedNatTrans (F.comp V J) (G.comp V J) where
  app X := α.app X ≫ J.map (F.obj X) (G.obj X)
  naturality X Y := by
    have h := congrArg (fun f => f ≫ J.map (F.obj X) (G.obj Y)) (α.naturality X Y)
    dsimp [Center.ofBraided, Center.ofBraidedObj] at h ⊢
    dsimp [EnrichedFunctor.comp]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]
    rw [← J.map_comp, ← J.map_comp]
    simpa only [Category.assoc] using h

/-- Postcomposition maps the unit-shaped component by the enriched hom map. -/
@[simp]
theorem whiskerRight_app
    {F G : EnrichedFunctor V C D} (α : UnitGradedNatTrans F G)
    (J : EnrichedFunctor V D E) (X : C) :
    (whiskerRight α J).app X = α.app X ≫ J.map (F.obj X) (G.obj X) := by
  unfold whiskerRight
  rfl

/-- Postcomposition preserves the identity whole unit-graded transformation. -/
@[simp]
theorem whiskerRight_id
    (F : EnrichedFunctor V C D) (J : EnrichedFunctor V D E) :
    whiskerRight (id F) J = id (F.comp V J) := by
  apply GradedNatTrans.ext
  funext X
  rw [whiskerRight_app, id_app, id_app]
  dsimp [EnrichedFunctor.comp]
  exact J.map_id (F.obj X)

/-- Postcomposition preserves vertical composition of whole transformations. -/
theorem whiskerRight_comp
    {F G H : EnrichedFunctor V C D}
    (α : UnitGradedNatTrans F G) (γ : UnitGradedNatTrans G H)
    (J : EnrichedFunctor V D E) :
    whiskerRight (comp α γ) J = comp (whiskerRight α J) (whiskerRight γ J) := by
  apply GradedNatTrans.ext
  funext X
  have h := congrArg (ForgetEnrichment.homTo (C := E) V)
    (J.forget.map_comp (ForgetEnrichment.homOf V (α.app X))
      (ForgetEnrichment.homOf V (γ.app X)))
  simp only [EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.to_of] at h
  rw [whiskerRight_app, comp_app, comp_app, whiskerRight_app, whiskerRight_app]
  dsimp [EnrichedFunctor.comp, eHomEquiv, ForgetEnrichment.enrichedOrdinaryCategory,
    ForgetEnrichment.homTo, ForgetEnrichment.homOf, ForgetEnrichment.of,
    ForgetEnrichment.to] at h ⊢
  exact h

end TauCeti.UnitGradedNatTrans
