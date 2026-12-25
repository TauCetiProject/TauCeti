/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation.Composition
public import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Precomposition of graded natural transformations

Left whiskering precomposes a graded natural transformation by an enriched functor,
with the same central grading object. This module gives its component formula and
unit-graded identity, composition, and forgetful compatibility laws. These operations
make restriction along enriched functors act on graded transformations.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Precompose a degree-`A` graded natural transformation by an enriched functor `J`.
The result goes from `J.comp V F` to `J.comp V G`, with components `α.app (J.obj X)`. -/
noncomputable def gradedWhiskerLeft (J : EnrichedFunctor V C D)
    {A : Center V} {F G : EnrichedFunctor V D E} (α : GradedNatTrans A F G) :
    GradedNatTrans A (J.comp V F) (J.comp V G) where
  app X := α.app (J.obj X)
  naturality X Y := by
    have h := congrArg (fun f => (A.1 ◁ J.map X Y) ≫ f)
      (α.naturality (J.obj X) (J.obj Y))
    dsimp [EnrichedFunctor.comp]
    simpa only [A.2.naturality_assoc, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc] using h

/-- A component of precomposition is the original component at the image object. -/
@[simp]
theorem gradedWhiskerLeft_app (J : EnrichedFunctor V C D)
    {A : Center V} {F G : EnrichedFunctor V D E} (α : GradedNatTrans A F G) (X : C) :
    (J.gradedWhiskerLeft α).app X = α.app (J.obj X) := by
  rfl

/-- Precomposition preserves the existing unit-graded identity. -/
@[simp]
theorem unitGradedWhiskerLeft_id [BraidedCategory V]
    (J : EnrichedFunctor V C D) (F : EnrichedFunctor V D E) :
    J.gradedWhiskerLeft (TauCeti.UnitGradedNatTrans.id F) =
      TauCeti.UnitGradedNatTrans.id (J.comp V F) := by
  ext X
  simp only [gradedWhiskerLeft_app, TauCeti.UnitGradedNatTrans.id_app]
  dsimp [EnrichedFunctor.comp]

/-- Precomposition preserves the existing vertical composition. -/
@[simp]
theorem unitGradedWhiskerLeft_comp [BraidedCategory V] (J : EnrichedFunctor V C D)
    {F G H : EnrichedFunctor V D E}
    (α : TauCeti.UnitGradedNatTrans F G) (γ : TauCeti.UnitGradedNatTrans G H) :
    J.gradedWhiskerLeft (TauCeti.UnitGradedNatTrans.comp α γ) =
      TauCeti.UnitGradedNatTrans.comp (J.gradedWhiskerLeft α) (J.gradedWhiskerLeft γ) := by
  ext X
  simp only [gradedWhiskerLeft_app, TauCeti.UnitGradedNatTrans.comp_app]
  -- Composite functors have the same object function as iterated application.
  rfl

/-- Forgetting unit-graded precomposition agrees with Mathlib's enriched left whiskering. -/
@[simp]
theorem unitGradedToOrdinary_whiskerLeft [BraidedCategory V]
    (J : EnrichedFunctor V C D) {F G : EnrichedFunctor V D E}
    (α : TauCeti.UnitGradedNatTrans F G) :
    TauCeti.UnitGradedNatTrans.toOrdinary (J.gradedWhiskerLeft α) =
      (EnrichedCat.whiskerLeft J ⟨TauCeti.UnitGradedNatTrans.toOrdinary α⟩).out := by
  ext X
  simp only [TauCeti.UnitGradedNatTrans.toOrdinary_app', gradedWhiskerLeft_app,
    EnrichedCat.whiskerLeft_out_app, ForgetEnrichment.to_of]
  -- The composite object projections are F.obj (J.obj (ForgetEnrichment.to V X)) and
  -- G.obj (J.obj (ForgetEnrichment.to V X)). The forgetful object projection wraps these
  -- in ForgetEnrichment.of, so both sides are homOf of the same component at J.obj (to V X).
  rfl

end CategoryTheory.EnrichedFunctor
