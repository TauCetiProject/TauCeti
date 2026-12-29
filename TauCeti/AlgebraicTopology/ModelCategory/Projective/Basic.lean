/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import TauCeti.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Projective weak equivalences, fibrations and cofibrations of diagrams

For any index category `J`, weak equivalences and fibrations in `J ⥤ C` are defined levelwise, and
projective cofibrations by their left lifting property against the levelwise trivial fibrations.
This file does not construct a model structure; for spans, see
`TauCeti.AlgebraicTopology.ModelCategory.Projective.Span`.

The instances are scoped in `HomotopicalAlgebra.Projective`, since `J ⥤ C` carries other model
structures as well; use `open scoped HomotopicalAlgebra.Projective` to activate them.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {J : Type*} [Category* J] {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of diagrams are defined levelwise. -/
scoped instance categoryWithWeakEquivalencesFunctor : CategoryWithWeakEquivalences (J ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory J

lemma weakEquivalences_functor_def :
    weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J := rfl

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (J ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_functor_def]
  infer_instance

/-- A map of diagrams is a weak equivalence exactly when every component is a weak equivalence. -/
@[simp]
lemma weakEquivalence_functor_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_functor_def]
  -- Membership in the levelwise class is by definition the condition on all components.
  exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of diagrams are defined levelwise. -/
scoped instance categoryWithFibrationsFunctor : CategoryWithFibrations (J ⥤ C) where
  fibrations := (fibrations C).functorCategory J

lemma fibrations_functor_def : fibrations (J ⥤ C) = (fibrations C).functorCategory J := rfl

/-- A map of diagrams is a fibration exactly when every component is a fibration. -/
@[simp]
lemma fibration_functor_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_functor_def]
  -- Membership in the levelwise class is by definition the condition on all components.
  exact Iff.rfl

/-- If fibrations in `C` are closed under isomorphisms, a diagram is projectively fibrant exactly
when all its objects are fibrant. -/
@[simp high]
lemma isFibrant_functor_iff [HasTerminal C] [(fibrations C).RespectsIso] (S : J ⥤ C) :
    IsFibrant S ↔ ∀ j, IsFibrant (S.obj j) := by
  rw [isFibrant_iff, fibration_functor_iff]
  exact forall_congr' fun j ↦ (isFibrant_iff_of_isTerminal _
    (terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _)).symm

end Fibrations

section TrivialFibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations of diagrams are defined by their left lifting property against
levelwise trivial fibrations. -/
scoped instance categoryWithCofibrationsFunctor : CategoryWithCofibrations (J ⥤ C) where
  cofibrations := ((trivialFibrations C).functorCategory J).llp

lemma cofibrations_functor_def :
    cofibrations (J ⥤ C) = ((trivialFibrations C).functorCategory J).llp := rfl

/-- A map of diagrams is a trivial fibration exactly when every component is a trivial
fibration. -/
lemma trivialFibrations_functor_eq :
    trivialFibrations (J ⥤ C) = (trivialFibrations C).functorCategory J := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

end TrivialFibrations

end HomotopicalAlgebra.Projective
