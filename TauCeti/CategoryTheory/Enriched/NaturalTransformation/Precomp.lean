/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Precomposition of whole unit-graded natural transformations

The stored graded naturality square is pulled back along the entire hom-object map of an
arbitrary enriched functor. The unit bridge in the existing main natural-transformation module
is used in both directions; no ordinary-to-graded naturality implication is assumed.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u₁ u₂ u₃

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Precomposition retains the full unit-graded naturality square. -/
noncomputable def whiskerLeft (J : EnrichedFunctor V C D)
    {F G : EnrichedFunctor V D E} (α : UnitGradedNatTrans F G) :
    UnitGradedNatTrans (J.comp V F) (J.comp V G) where
  app X := α.app (J.obj X)
  naturality X Y := by
    have hα := (unitGradedNaturality_iff F G (J.obj X) (J.obj Y)
      (α.app (J.obj X)) (α.app (J.obj Y))).mp (α.naturality (J.obj X) (J.obj Y))
    dsimp [Center.ofBraided, Center.ofBraidedObj]
    apply (unitGradedNaturality_iff (J.comp V F) (J.comp V G) X Y _ _).mpr
    -- Precompose the whole hom-object square, not its unit-shaped evaluations.
    -- Expand the composed functor also inside the endpoints of the enriched whiskers.
    dsimp [EnrichedFunctor.comp, ForgetEnrichment.of, ForgetEnrichment.to,
      ForgetEnrichment.homOf] at hα ⊢
    calc
      (J.map X Y ≫ F.map (J.obj X) (J.obj Y)) ≫
          eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj (J.obj X)))
            (ForgetEnrichment.homOf V (α.app (J.obj Y))) =
        J.map X Y ≫ (F.map (J.obj X) (J.obj Y) ≫
          eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj (J.obj X)))
            (ForgetEnrichment.homOf V (α.app (J.obj Y)))) := Category.assoc _ _ _
      _ = J.map X Y ≫ (G.map (J.obj X) (J.obj Y) ≫
          eHomWhiskerRight V (ForgetEnrichment.homOf V (α.app (J.obj X)))
            (ForgetEnrichment.of V (G.obj (J.obj Y)))) :=
        congrArg (fun f ↦ J.map X Y ≫ f) hα
      _ = (J.map X Y ≫ G.map (J.obj X) (J.obj Y)) ≫
          eHomWhiskerRight V (ForgetEnrichment.homOf V (α.app (J.obj X)))
            (ForgetEnrichment.of V (G.obj (J.obj Y))) := (Category.assoc _ _ _).symm

/-- A component of precomposition is the original component at the image object. -/
@[simp]
theorem whiskerLeft_app (J : EnrichedFunctor V C D)
    {F G : EnrichedFunctor V D E} (α : UnitGradedNatTrans F G) (X : C) :
    (whiskerLeft J α).app X = α.app (J.obj X) := by
  rfl

/-- Precomposition preserves the existing unit-graded identity. -/
@[simp]
theorem whiskerLeft_id (J : EnrichedFunctor V C D) (F : EnrichedFunctor V D E) :
    whiskerLeft J (id F) = id (J.comp V F) := by
  ext X
  simp only [whiskerLeft_app, id_app]
  dsimp [EnrichedFunctor.comp]

/-- Precomposition preserves the existing vertical composition. -/
@[simp]
theorem whiskerLeft_comp (J : EnrichedFunctor V C D)
    {F G H : EnrichedFunctor V D E}
    (α : UnitGradedNatTrans F G) (γ : UnitGradedNatTrans G H) :
    whiskerLeft J (comp α γ) = comp (whiskerLeft J α) (whiskerLeft J γ) := by
  ext X
  simp only [whiskerLeft_app, comp_app]
  dsimp [EnrichedFunctor.comp]
  rfl

end TauCeti.UnitGradedNatTrans
