/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import TauCeti.CategoryTheory.MorphismProperty.Latching.Span

/-!
# The projective model structure on spans

Weak equivalences and fibrations of spans are levelwise. A map of spans is a projective cofibration
when its component at the vertex is a cofibration and the relative latching map of each leg is a
cofibration. A span is cofibrant exactly when its three objects are cofibrant and its legs are
cofibrations.

The instances are scoped in `HomotopicalAlgebra.Projective`, since `WalkingSpan ⥤ C` carries other
model structures as well; use `open scoped HomotopicalAlgebra.Projective` to activate them.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.12.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of spans are defined levelwise. -/
scoped instance categoryWithWeakEquivalencesSpan :
    CategoryWithWeakEquivalences (WalkingSpan ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory WalkingSpan

lemma weakEquivalences_span_def : weakEquivalences (WalkingSpan ⥤ C) =
    (weakEquivalences C).functorCategory WalkingSpan := rfl

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (WalkingSpan ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_span_def]
  infer_instance

/-- A map of spans is a weak equivalence exactly when every component is a weak equivalence. -/
@[simp]
lemma weakEquivalence_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_span_def]
  exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of spans are defined levelwise. -/
scoped instance categoryWithFibrationsSpan : CategoryWithFibrations (WalkingSpan ⥤ C) where
  fibrations := (fibrations C).functorCategory WalkingSpan

lemma fibrations_span_def : fibrations (WalkingSpan ⥤ C) =
    (fibrations C).functorCategory WalkingSpan := rfl

/-- A map of spans is a fibration exactly when every component is a fibration. -/
@[simp]
lemma fibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_span_def]
  exact Iff.rfl

end Fibrations

section TrivialFibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations of spans are defined by their left lifting property against levelwise
trivial fibrations; `cofibration_span_iff` gives their latching characterization. -/
scoped instance categoryWithCofibrationsSpan : CategoryWithCofibrations (WalkingSpan ⥤ C) where
  cofibrations := ((trivialFibrations C).functorCategory WalkingSpan).llp

lemma cofibrations_span_def : cofibrations (WalkingSpan ⥤ C) =
    ((trivialFibrations C).functorCategory WalkingSpan).llp := rfl

/-- A map of spans is a trivial fibration exactly when every component is a trivial fibration. -/
lemma trivialFibrations_span_eq : trivialFibrations (WalkingSpan ⥤ C) =
    (trivialFibrations C).functorCategory WalkingSpan := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

end TrivialFibrations

section Model

variable [ModelCategory C]

/-- Projective cofibrations of spans are the maps satisfying the cofibration latching condition. -/
lemma cofibrations_span_eq_spanLatching :
    cofibrations (WalkingSpan ⥤ C) = (cofibrations C).spanLatching := by
  rw [cofibrations_span_def]
  exact llp_eq_of_wfs _ _

instance : IsWeakFactorizationSystem (cofibrations (WalkingSpan ⥤ C))
    (trivialFibrations (WalkingSpan ⥤ C)) := by
  rw [cofibrations_span_eq_spanLatching, trivialFibrations_span_eq]
  infer_instance

/-- A map of spans is a projective trivial cofibration exactly when its vertex component and its
two relative latching maps are trivial cofibrations. -/
lemma trivialCofibrations_span_eq_spanLatching :
    trivialCofibrations (WalkingSpan ⥤ C) = (trivialCofibrations C).spanLatching := by
  ext S T φ
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff,
    cofibrations_span_eq_spanLatching, weakEquivalences_span_def,
    mem_spanLatching_iff, mem_spanLatching_iff,
    ← trivialCofibrations_arrow_eq_arrowLatching]
  simp only [mem_trivialCofibrations_iff, weakEquivalence_iff,
    cofibration_iff, cofibrations_arrow_eq_arrowLatching]
  constructor
  · rintro ⟨⟨hc0, hcL, hcR⟩, hw⟩
    exact ⟨⟨hc0, hw WalkingSpan.zero⟩,
      ⟨hcL, ⟨hw WalkingSpan.zero, hw WalkingSpan.left⟩⟩,
      ⟨hcR, ⟨hw WalkingSpan.zero, hw WalkingSpan.right⟩⟩⟩
  · rintro ⟨⟨hc0, hw0⟩, ⟨hcL, ⟨_, hwL⟩⟩, ⟨hcR, ⟨_, hwR⟩⟩⟩
    refine ⟨⟨hc0, hcL, hcR⟩, ?_⟩
    rintro (_ | _ | _)
    exacts [hw0, hwL, hwR]

instance : IsWeakFactorizationSystem (trivialCofibrations (WalkingSpan ⥤ C))
    (fibrations (WalkingSpan ⥤ C)) := by
  rw [trivialCofibrations_span_eq_spanLatching, fibrations_span_def]
  infer_instance

/-- The projective model structure on the category of spans. -/
scoped instance modelCategorySpan : ModelCategory (WalkingSpan ⥤ C) :=
  ModelCategory.mk' (WalkingSpan ⥤ C)

/-- A map of spans is a projective cofibration exactly when its vertex component and its two
actual relative-latching maps are cofibrations. -/
@[simp]
lemma cofibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Cofibration φ ↔ Cofibration (φ.app WalkingSpan.zero) ∧
      Cofibration (arrowLatchingMap (spanLeftArrow φ)) ∧
      Cofibration (arrowLatchingMap (spanRightArrow φ)) := by
  simp only [cofibration_iff, cofibrations_span_eq_spanLatching, spanLatching_iff]

/-- Every component of a projective cofibration of spans is a cofibration. -/
lemma cofibration_span_app {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hφ : Cofibration φ) (j : WalkingSpan) : Cofibration (φ.app j) := by
  rw [cofibration_iff, cofibrations_span_eq_spanLatching] at hφ
  exact (cofibration_iff _).2 ((cofibrations C).spanLatching_le_functorCategory φ hφ j)

/-- A span is projectively cofibrant exactly when its three objects are cofibrant and its two legs
are cofibrations. -/
@[simp high]
lemma isCofibrant_span_iff (S : WalkingSpan ⥤ C) :
    IsCofibrant S ↔
      (IsCofibrant (S.obj WalkingSpan.zero) ∧ IsCofibrant (S.obj WalkingSpan.left) ∧
        IsCofibrant (S.obj WalkingSpan.right)) ∧
      Cofibration (S.map WalkingSpan.Hom.fst) ∧ Cofibration (S.map WalkingSpan.Hom.snd) := by
  have hi (j : WalkingSpan) : IsInitial ((⊥_ (WalkingSpan ⥤ C)).obj j) :=
    initialIsInitial.isInitialObj ((evaluation _ C).obj j) _
  have h0 := hi WalkingSpan.zero
  -- Along each leg, the map from the initial span has initial objects as its source.
  have hleg {j : WalkingSpan} (f : WalkingSpan.zero ⟶ j) :
      (cofibrations C).arrowLatching (legArrow f (initial.to S)) ↔
        cofibrations C ((initial.to S).app WalkingSpan.zero) ∧ cofibrations C (S.map f) :=
    arrowLatching_iff_of_isInitial _ _ h0 (hi j)
  constructor
  · intro hS
    have h : (cofibrations C).spanLatching (initial.to S) := by
      rw [← cofibrations_span_eq_spanLatching, ← cofibration_iff]
      exact hS
    rcases (mem_spanLatching_iff _ _).1 h with ⟨hc0, hcL, hcR⟩
    rw [hleg] at hcL hcR
    have hcof0 : IsCofibrant (S.obj WalkingSpan.zero) :=
      (isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).2
        ((cofibration_iff _).2 hc0)
    have : IsCofibrant (S.obj WalkingSpan.zero) := hcof0
    have : Cofibration (S.map WalkingSpan.Hom.fst) := (cofibration_iff _).2 hcL.2
    have : Cofibration (S.map WalkingSpan.Hom.snd) := (cofibration_iff _).2 hcR.2
    exact ⟨⟨hcof0, isCofibrant_of_cofibration (S.map WalkingSpan.Hom.fst),
      isCofibrant_of_cofibration (S.map WalkingSpan.Hom.snd)⟩, inferInstance, inferInstance⟩
  · rintro ⟨⟨hcof0, _hcofL, _hcofR⟩, hfst, hsnd⟩
    rw [isCofibrant_iff, cofibration_iff, cofibrations_span_eq_spanLatching]
    have hc0 : cofibrations C ((initial.to S).app WalkingSpan.zero) :=
      (cofibration_iff _).1
        ((isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).1 hcof0)
    refine (mem_spanLatching_iff _ _).2 ⟨hc0, ?_, ?_⟩
    · exact (hleg _).2
        ⟨hc0, (cofibration_iff _).1 hfst⟩
    · exact (hleg _).2
        ⟨hc0, (cofibration_iff _).1 hsnd⟩

/-- A span is projectively fibrant exactly when its three objects are fibrant. -/
@[simp high]
lemma isFibrant_span_iff (S : WalkingSpan ⥤ C) : IsFibrant S ↔ ∀ j, IsFibrant (S.obj j) := by
  rw [isFibrant_iff, fibration_span_iff]
  exact forall_congr' fun j ↦ (isFibrant_iff_of_isTerminal _
    (terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _)).symm

end Model

end HomotopicalAlgebra.Projective
