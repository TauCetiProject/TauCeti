/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Precomposition of graded natural transformations

The stored graded naturality square is pulled back along the entire hom-object map of an
arbitrary enriched functor. The construction works for every central grading object; the
identity, composition, and forgetful laws then specialize it to the monoidal unit.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

/-- Precomposition retains the full naturality square at every central grading object. -/
noncomputable def gradedWhiskerLeft (J : EnrichedFunctor V C D)
    {A : Center V} {F G : EnrichedFunctor V D E} (α : GradedNatTrans A F G) :
    GradedNatTrans A (J.comp V F) (J.comp V G) where
  app X := α.app (J.obj X)
  naturality X Y := by
    have h := congrArg (fun f => (A.1 ◁ J.map X Y) ≫ f)
      (α.naturality (J.obj X) (J.obj Y))
    dsimp [EnrichedFunctor.comp]
    conv_lhs at h => rw [tensorHom_def]
    conv_rhs at h => rw [tensorHom_def']
    conv_lhs => rw [tensorHom_def, comp_whiskerRight]
    conv_rhs => rw [tensorHom_def', whiskerLeft_comp]
    simp only [Category.assoc] at h ⊢
    rw [← A.2.naturality_assoc]
    exact h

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
  dsimp [EnrichedFunctor.comp]
  rfl

/-- Forgetting a unit-graded precomposition agrees with ordinary left whiskering,
transported across the canonical forgetful composition isomorphisms. -/
@[simp]
theorem unitGradedToOrdinary_whiskerLeft [BraidedCategory V]
    (J : EnrichedFunctor V C D) {F G : EnrichedFunctor V D E}
    (α : TauCeti.UnitGradedNatTrans F G) :
    TauCeti.UnitGradedNatTrans.toOrdinary (J.gradedWhiskerLeft α) =
      (J.forgetComp F).hom ≫ J.forget.whiskerLeft
        (TauCeti.UnitGradedNatTrans.toOrdinary α) ≫ (J.forgetComp G).inv := by
  ext X
  have hX := TauCeti.UnitGradedNatTrans.toOrdinary_app (J.gradedWhiskerLeft α)
    (ForgetEnrichment.to V X)
  simp only [gradedWhiskerLeft_app, ForgetEnrichment.of_to] at hX
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    EnrichedFunctor.forgetComp_hom_app, EnrichedFunctor.forgetComp_inv_app,
    EnrichedFunctor.forget_obj, TauCeti.UnitGradedNatTrans.toOrdinary_app]
  erw [Category.id_comp, Category.comp_id]
  exact hX

end CategoryTheory.EnrichedFunctor
