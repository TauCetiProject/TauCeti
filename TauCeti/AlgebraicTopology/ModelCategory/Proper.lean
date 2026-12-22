/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Over

/-!
# Left and right proper model categories

A category with weak equivalences and cofibrations is *left proper* when the pushout of a weak
equivalence along a cofibration is a weak equivalence; dually, a category with weak equivalences
and fibrations is *right proper* when the pullback of a weak equivalence along a fibration is a
weak equivalence. In a left proper model category pushouts along cofibrations are homotopy
pushouts, and properness is the standing hypothesis for left and right Bousfield localization.

The definitions only involve the classes of morphisms, so they apply to any model category and to
the categories with weak equivalences and (co)fibrations that precede the construction of a model
structure.

## Main definitions and results

* `HomotopicalAlgebra.IsLeftProper`, `HomotopicalAlgebra.IsRightProper`: the two properness
  conditions, stated as Mathlib's
  `CategoryTheory.MorphismProperty.IsStableUnderCobaseChangeAgainst` and
  `CategoryTheory.MorphismProperty.IsStableUnderBaseChangeAgainst` for the weak equivalences
  against the cofibrations and the fibrations.
* `HomotopicalAlgebra.isLeftProper_iff`, `HomotopicalAlgebra.isRightProper_iff`: the same
  conditions stated on pushout and pullback squares.
* `HomotopicalAlgebra.isLeftProper_op_iff`, `HomotopicalAlgebra.isRightProper_op_iff`: `C` is
  right proper exactly when `Cᵒᵖ` is left proper, and left proper exactly when `Cᵒᵖ` is right
  proper, for the opposite classes of morphisms.
* Properness passes to the categories `Over S` and `Under S` with the classes of morphisms of
  `Mathlib.AlgebraicTopology.ModelCategory.Over`. Pushouts in `Under S` and pullbacks in `Over S`
  are computed in `C`; pushouts in `Over S` and pullbacks in `Under S` are computed in `C` when
  these exist in `C`, which is the case in a model category.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Definition A.2.4.1.
* P. S. Hirschhorn, *Model categories and their localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003, Definition 13.1.1.
-/

public section

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- A category with weak equivalences and cofibrations is *left proper* when the pushout of a
weak equivalence along a cofibration is a weak equivalence, that is, when the weak equivalences
are stable under cobase change along cofibrations. See `isLeftProper_iff` for the statement on
pushout squares. -/
abbrev IsLeftProper [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C] : Prop :=
  (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)

/-- A category with weak equivalences and fibrations is *right proper* when the pullback of a
weak equivalence along a fibration is a weak equivalence, that is, when the weak equivalences are
stable under base change along fibrations. See `isRightProper_iff` for the statement on pullback
squares. -/
abbrev IsRightProper [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] : Prop :=
  (weakEquivalences C).IsStableUnderBaseChangeAgainst (fibrations C)

variable [CategoryWithWeakEquivalences C]

/-- A category is left proper exactly when, in every pushout square `IsPushout t l r b` whose map
`l` is a cofibration and whose map `t` is a weak equivalence, the map `b` parallel to `t` is a
weak equivalence. -/
lemma isLeftProper_iff [CategoryWithCofibrations C] :
    IsLeftProper C ↔ ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
      IsPushout t l r b → Cofibration l → WeakEquivalence t → WeakEquivalence b := by
  refine ⟨fun H _ _ _ _ t l r b h hl ht ↦ ?_, fun H ↦ ⟨fun _ _ l hl ↦ ⟨fun h ht ↦ ?_⟩⟩⟩
  · rw [weakEquivalence_iff] at ht ⊢
    exact (H.isStableUnderCobaseChangeAlong l hl.mem).of_isPushout h.flip ht
  · rw [← weakEquivalence_iff] at ht ⊢
    exact H h.flip ⟨hl⟩ ht

/-- A category is right proper exactly when, in every pullback square `IsPullback t l r b` whose
map `r` is a fibration and whose map `b` is a weak equivalence, the map `t` parallel to `b` is a
weak equivalence. -/
lemma isRightProper_iff [CategoryWithFibrations C] :
    IsRightProper C ↔ ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
      IsPullback t l r b → Fibration r → WeakEquivalence b → WeakEquivalence t := by
  refine ⟨fun H _ _ _ _ t l r b h hr hb ↦ ?_, fun H ↦ ⟨fun _ _ r hr ↦ ⟨fun h hb ↦ ?_⟩⟩⟩
  · rw [weakEquivalence_iff] at hb ⊢
    exact (H.isStableUnderBaseChangeAlong r hr.mem).of_isPullback h.flip hb
  · rw [← weakEquivalence_iff] at hb ⊢
    exact H h.flip ⟨hr⟩ hb

variable {C} in
/-- In a left proper category, the pushout of a weak equivalence along a cofibration is a weak
equivalence: in a pushout square `IsPushout t l r b` whose map `l` is a cofibration and whose map
`t` is a weak equivalence, the map `b` parallel to `t` is a weak equivalence. -/
lemma IsLeftProper.weakEquivalence_of_isPushout [CategoryWithCofibrations C] [IsLeftProper C]
    {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPushout t l r b) [Cofibration l] [WeakEquivalence t] : WeakEquivalence b :=
  (isLeftProper_iff C).1 ‹_› h ‹_› ‹_›

variable {C} in
/-- In a right proper category, the pullback of a weak equivalence along a fibration is a weak
equivalence: in a pullback square `IsPullback t l r b` whose map `r` is a fibration and whose map
`b` is a weak equivalence, the map `t` parallel to `b` is a weak equivalence. -/
lemma IsRightProper.weakEquivalence_of_isPullback [CategoryWithFibrations C] [IsRightProper C]
    {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPullback t l r b) [Fibration r] [WeakEquivalence b] : WeakEquivalence t :=
  (isRightProper_iff C).1 ‹_› h ‹_› ‹_›

section Opposite

/-- A category is right proper exactly when its opposite is left proper. -/
lemma isLeftProper_op_iff [CategoryWithFibrations C] :
    IsLeftProper Cᵒᵖ ↔ IsRightProper C := by
  rw [isLeftProper_iff, isRightProper_iff]
  refine ⟨fun H _ _ _ _ _ _ _ _ h _ _ ↦ ?_, fun H _ _ _ _ _ _ _ _ h _ _ ↦ ?_⟩
  · rw [← weakEquivalences_op_iff]
    exact H h.op inferInstance inferInstance
  · rw [← weakEquivalences_unop_iff]
    exact H h.unop inferInstance inferInstance

/-- A category is left proper exactly when its opposite is right proper. -/
lemma isRightProper_op_iff [CategoryWithCofibrations C] :
    IsRightProper Cᵒᵖ ↔ IsLeftProper C := by
  rw [isLeftProper_iff, isRightProper_iff]
  refine ⟨fun H _ _ _ _ _ _ _ _ h _ _ ↦ ?_, fun H _ _ _ _ _ _ _ _ h _ _ ↦ ?_⟩
  · rw [← weakEquivalences_op_iff]
    exact H h.op inferInstance inferInstance
  · rw [← weakEquivalences_unop_iff]
    exact H h.unop inferInstance inferInstance

instance [CategoryWithFibrations C] [IsRightProper C] : IsLeftProper Cᵒᵖ :=
  (isLeftProper_op_iff C).2 inferInstance

instance [CategoryWithCofibrations C] [IsLeftProper C] : IsRightProper Cᵒᵖ :=
  (isRightProper_op_iff C).2 inferInstance

end Opposite

section Over

/-! The forgetful functors `Over.forget S` and `Under.forget S` send a morphism `f` to `f.left`
and `f.right` by definition, so the image of a square under them is stated directly on these
components, for which the instances of `Mathlib.AlgebraicTopology.ModelCategory.Over` apply. -/

variable {C} (S : C)

instance [CategoryWithCofibrations C] [IsLeftProper C] : IsLeftProper (Under S) :=
  (isLeftProper_iff _).2 fun _ _ _ _ t l r b h _ _ ↦ by
    rw [weakEquivalences_under_iff]
    have h' : IsPushout t.right l.right r.right b.right := h.map (Under.forget S)
    exact IsLeftProper.weakEquivalence_of_isPushout h'

instance [CategoryWithCofibrations C] [IsLeftProper C] [HasPushouts C] :
    IsLeftProper (Over S) :=
  (isLeftProper_iff _).2 fun _ _ _ _ t l r b h _ _ ↦ by
    rw [weakEquivalences_over_iff]
    have h' : IsPushout t.left l.left r.left b.left := h.map (Over.forget S)
    exact IsLeftProper.weakEquivalence_of_isPushout h'

instance [CategoryWithFibrations C] [IsRightProper C] : IsRightProper (Over S) :=
  (isRightProper_iff _).2 fun _ _ _ _ t l r b h _ _ ↦ by
    rw [weakEquivalences_over_iff]
    have h' : IsPullback t.left l.left r.left b.left := h.map (Over.forget S)
    exact IsRightProper.weakEquivalence_of_isPullback h'

instance [CategoryWithFibrations C] [IsRightProper C] [HasPullbacks C] :
    IsRightProper (Under S) :=
  (isRightProper_iff _).2 fun _ _ _ _ t l r b h _ _ ↦ by
    rw [weakEquivalences_under_iff]
    have h' : IsPullback t.right l.right r.right b.right := h.map (Under.forget S)
    exact IsRightProper.weakEquivalence_of_isPullback h'

end Over

end HomotopicalAlgebra
