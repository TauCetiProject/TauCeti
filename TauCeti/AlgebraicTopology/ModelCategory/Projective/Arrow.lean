/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Comma
public import TauCeti.CategoryTheory.MorphismProperty.FunctorCategory
public import TauCeti.CategoryTheory.MorphismProperty.Latching.Arrow

/-!
# The projective model structure on arrows

This file constructs the projective model structure on `Arrow C`. Weak equivalences and fibrations
are levelwise. A cofibration is characterized by its source component and its relative latching
map, and an object is cofibrant exactly when its source is cofibrant and its map is a cofibration.

The instances are scoped in `HomotopicalAlgebra.Projective`, since `Arrow C` carries other model
structures as well; use `open scoped HomotopicalAlgebra.Projective` to activate them.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.11.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of arrows are defined levelwise. -/
scoped instance categoryWithWeakEquivalencesArrow : CategoryWithWeakEquivalences (Arrow C) where
  weakEquivalences := (weakEquivalences C).arrow

lemma weakEquivalences_arrow_def :
    weakEquivalences (Arrow C) = (weakEquivalences C).arrow := rfl

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (Arrow C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_arrow_def]
  infer_instance

/-- A map of arrows is a weak equivalence exactly when both components are weak equivalences. -/
@[simp]
lemma weakEquivalence_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    WeakEquivalence φ ↔ WeakEquivalence φ.left ∧ WeakEquivalence φ.right := by
  simp only [weakEquivalence_iff, weakEquivalences_arrow_def]
  -- Membership in `MorphismProperty.arrow` is by definition the condition on both components.
  exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of arrows are defined levelwise. -/
scoped instance categoryWithFibrationsArrow : CategoryWithFibrations (Arrow C) where
  fibrations := (fibrations C).arrow

lemma fibrations_arrow_def : fibrations (Arrow C) = (fibrations C).arrow := rfl

instance [(fibrations C).RespectsIso] : (fibrations (Arrow C)).RespectsIso := by
  rw [fibrations_arrow_def]
  infer_instance

/-- A map of arrows is a fibration exactly when both components are fibrations. -/
@[simp]
lemma fibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Fibration φ ↔ Fibration φ.left ∧ Fibration φ.right := by
  simp only [fibration_iff, fibrations_arrow_def]
  -- Membership in `MorphismProperty.arrow` is by definition the condition on both components.
  exact Iff.rfl

/-- If fibrations in `C` are closed under isomorphisms, an arrow is projectively fibrant exactly
when its source and target are fibrant. -/
@[simp high]
lemma isFibrant_arrow_iff [HasTerminal C] [(fibrations C).RespectsIso] (f : Arrow C) :
    IsFibrant f ↔ IsFibrant f.left ∧ IsFibrant f.right := by
  have h : IsTerminal (CategoryTheory.Arrow.mk (𝟙 (⊤_ C))) :=
    IsTerminal.ofUniqueHom
      (fun _ ↦ CategoryTheory.Arrow.homMk (terminal.from _) (terminal.from _)
        (terminalIsTerminal.hom_ext _ _))
      fun _ _ ↦ CategoryTheory.Arrow.hom_ext _ _ (terminalIsTerminal.hom_ext _ _)
        (terminalIsTerminal.hom_ext _ _)
  rw [isFibrant_iff_of_isTerminal (h.from f) h, fibration_arrow_iff,
    ← isFibrant_iff_of_isTerminal _ terminalIsTerminal,
    ← isFibrant_iff_of_isTerminal _ terminalIsTerminal]

end Fibrations

section TrivialFibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations are initially defined by their left lifting property against levelwise
trivial fibrations; `cofibration_arrow_iff` gives their latching characterization. -/
scoped instance categoryWithCofibrationsArrow : CategoryWithCofibrations (Arrow C) where
  cofibrations := ((trivialFibrations C).arrow).llp

lemma cofibrations_arrow_def :
    cofibrations (Arrow C) = ((trivialFibrations C).arrow).llp := rfl

/-- A map of arrows is a trivial fibration exactly when both components are trivial fibrations. -/
lemma trivialFibrations_arrow_eq :
    trivialFibrations (Arrow C) = (trivialFibrations C).arrow := by
  ext X Y φ
  constructor
  · rintro ⟨⟨hfX, hfY⟩, hwX, hwY⟩
    exact ⟨⟨hfX, hwX⟩, hfY, hwY⟩
  · rintro ⟨⟨hfX, hwX⟩, hfY, hwY⟩
    exact ⟨⟨hfX, hfY⟩, hwX, hwY⟩

end TrivialFibrations

section Model

variable [ModelCategory C]

/-- Projective cofibrations of arrows are the maps satisfying the cofibration latching condition. -/
lemma cofibrations_arrow_eq_arrowLatching :
    cofibrations (Arrow C) = (cofibrations C).arrowLatching := by
  rw [cofibrations_arrow_def]
  exact llp_eq_of_wfs _ _

instance : IsWeakFactorizationSystem (cofibrations (Arrow C))
    (trivialFibrations (Arrow C)) := by
  rw [cofibrations_arrow_eq_arrowLatching, trivialFibrations_arrow_eq]
  infer_instance

/-- A map of arrows is a projective trivial cofibration exactly when its source component and
relative latching map are trivial cofibrations. -/
lemma trivialCofibrations_arrow_eq_arrowLatching :
    trivialCofibrations (Arrow C) = (trivialCofibrations C).arrowLatching := by
  ext f g φ
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff,
    cofibrations_arrow_eq_arrowLatching, weakEquivalences_arrow_def,
    arrowLatching_iff, arrowLatching_iff]
  constructor
  · rintro ⟨⟨hcl, hcc⟩, hwl, hwr⟩
    have hinl : trivialCofibrations C (pushout.inl f.hom φ.left) :=
      MorphismProperty.of_isPushout (.of_hasPushout f.hom φ.left) ⟨hcl, hwl⟩
    have hcomp : weakEquivalences C (pushout.inl f.hom φ.left ≫ arrowRelativeLatchingMap φ) := by
      rw [inl_arrowRelativeLatchingMap]
      exact hwr
    exact ⟨⟨hcl, hwl⟩, hcc, (weakEquivalences C).of_precomp _ _ hinl.2 hcomp⟩
  · rintro ⟨hl, hc⟩
    have h := (trivialCofibrations C).arrowLatching_le_arrow φ ((arrowLatching_iff _ φ).2 ⟨hl, hc⟩)
    exact ⟨⟨hl.1, hc.1⟩, hl.2, h.2.2⟩

instance : IsWeakFactorizationSystem (trivialCofibrations (Arrow C))
    (fibrations (Arrow C)) := by
  rw [trivialCofibrations_arrow_eq_arrowLatching, fibrations_arrow_def]
  infer_instance

/-- The projective model structure on the category of arrows. -/
scoped instance modelCategoryArrow : ModelCategory (Arrow C) := ModelCategory.mk' (Arrow C)

/-- A map of arrows is a projective cofibration exactly when its source component and its actual
relative-latching map are cofibrations. -/
@[simp]
lemma cofibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Cofibration φ ↔ Cofibration φ.left ∧ Cofibration (arrowRelativeLatchingMap φ) := by
  simp only [cofibration_iff, cofibrations_arrow_eq_arrowLatching, arrowLatching_iff]

/-- The target component of a projective cofibration of arrows is a cofibration. -/
lemma cofibration_arrow_right {f g : Arrow C} (φ : f ⟶ g) (hφ : Cofibration φ) :
    Cofibration φ.right := by
  rw [cofibration_iff, cofibrations_arrow_eq_arrowLatching] at hφ
  exact (cofibration_iff _).2 ((cofibrations C).arrowLatching_le_arrow φ hφ).2

/-- An arrow is projectively cofibrant exactly when its source is cofibrant and its map is a
cofibration. -/
@[simp high]
lemma isCofibrant_arrow_iff (f : Arrow C) :
    IsCofibrant f ↔ IsCofibrant f.left ∧ Cofibration f.hom := by
  have h0 : IsInitial (⊥_ (Arrow C)).left := initialIsInitial.isInitialObj Arrow.leftFunc _
  have h1 : IsInitial (⊥_ (Arrow C)).right := initialIsInitial.isInitialObj Arrow.rightFunc _
  rw [isCofibrant_iff, cofibration_iff, cofibrations_arrow_eq_arrowLatching,
    arrowLatching_iff_of_isInitial _ _ h0 h1]
  constructor
  · rintro ⟨hleft, hhom⟩
    exact ⟨(isCofibrant_iff_of_isInitial ((initial.to f).left) h0).2
      ((cofibration_iff _).2 hleft), (cofibration_iff _).2 hhom⟩
  · rintro ⟨hleft, hhom⟩
    exact ⟨(cofibration_iff _).1
      ((isCofibrant_iff_of_isInitial ((initial.to f).left) h0).1 hleft),
      (cofibration_iff _).1 hhom⟩

end Model

end HomotopicalAlgebra.Projective
