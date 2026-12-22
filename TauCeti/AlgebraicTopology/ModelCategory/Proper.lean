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
  conditions.
* `HomotopicalAlgebra.isLeftProper_op_iff`, `HomotopicalAlgebra.isRightProper_op_iff`: `C` is
  right proper exactly when `Cᵒᵖ` is left proper, and left proper exactly when `Cᵒᵖ` is right
  proper, for the opposite classes of morphisms.
* Properness passes to the categories `Over S` and `Under S` with the classes of morphisms of
  `Mathlib.AlgebraicTopology.ModelCategory.Over`. Pushouts in `Under S` and pullbacks in `Over S`
  are computed in `C`; pushouts in `Over S` and pullbacks in `Under S` are computed in `C` when
  these exist in `C`, which is the case in a model category.

The injective model structure on unbounded cochain complexes in an abelian category is both left
and right proper; the instances are in
`TauCeti.Algebra.Homology.ModelCategory.KInjective.ModelStructure`.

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
weak equivalence along a cofibration is a weak equivalence: in a pushout square
`IsPushout t l r b` whose map `l` is a cofibration and whose map `t` is a weak equivalence, the
map `b` parallel to `t` is a weak equivalence. -/
class IsLeftProper [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C] : Prop where
  weakEquivalence_of_isPushout {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPushout t l r b) [Cofibration l] [WeakEquivalence t] : WeakEquivalence b

/-- A category with weak equivalences and fibrations is *right proper* when the pullback of a
weak equivalence along a fibration is a weak equivalence: in a pullback square
`IsPullback t l r b` whose map `r` is a fibration and whose map `b` is a weak equivalence, the
map `t` parallel to `b` is a weak equivalence. -/
class IsRightProper [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] : Prop where
  weakEquivalence_of_isPullback {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPullback t l r b) [Fibration r] [WeakEquivalence b] : WeakEquivalence t

variable [CategoryWithWeakEquivalences C]

section Opposite

/-- A category is right proper exactly when its opposite is left proper. -/
lemma isLeftProper_op_iff [CategoryWithFibrations C] :
    IsLeftProper Cᵒᵖ ↔ IsRightProper C := by
  refine ⟨fun _ ↦ ⟨fun h _ _ ↦ ?_⟩, fun _ ↦ ⟨fun h _ _ ↦ ?_⟩⟩
  · rw [← weakEquivalences_op_iff]
    exact IsLeftProper.weakEquivalence_of_isPushout h.op
  · rw [← weakEquivalences_unop_iff]
    exact IsRightProper.weakEquivalence_of_isPullback h.unop

/-- A category is left proper exactly when its opposite is right proper. -/
lemma isRightProper_op_iff [CategoryWithCofibrations C] :
    IsRightProper Cᵒᵖ ↔ IsLeftProper C := by
  refine ⟨fun _ ↦ ⟨fun h _ _ ↦ ?_⟩, fun _ ↦ ⟨fun h _ _ ↦ ?_⟩⟩
  · rw [← weakEquivalences_op_iff]
    exact IsRightProper.weakEquivalence_of_isPullback h.op
  · rw [← weakEquivalences_unop_iff]
    exact IsLeftProper.weakEquivalence_of_isPushout h.unop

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

instance [CategoryWithCofibrations C] [IsLeftProper C] : IsLeftProper (Under S) where
  weakEquivalence_of_isPushout {_ _ _ _ t l r b} h _ _ := by
    rw [weakEquivalences_under_iff]
    have h' : IsPushout t.right l.right r.right b.right := h.map (Under.forget S)
    exact IsLeftProper.weakEquivalence_of_isPushout h'

instance [CategoryWithCofibrations C] [IsLeftProper C] [HasPushouts C] :
    IsLeftProper (Over S) where
  weakEquivalence_of_isPushout {_ _ _ _ t l r b} h _ _ := by
    rw [weakEquivalences_over_iff]
    have h' : IsPushout t.left l.left r.left b.left := h.map (Over.forget S)
    exact IsLeftProper.weakEquivalence_of_isPushout h'

instance [CategoryWithFibrations C] [IsRightProper C] : IsRightProper (Over S) where
  weakEquivalence_of_isPullback {_ _ _ _ t l r b} h _ _ := by
    rw [weakEquivalences_over_iff]
    have h' : IsPullback t.left l.left r.left b.left := h.map (Over.forget S)
    exact IsRightProper.weakEquivalence_of_isPullback h'

instance [CategoryWithFibrations C] [IsRightProper C] [HasPullbacks C] :
    IsRightProper (Under S) where
  weakEquivalence_of_isPullback {_ _ _ _ t l r b} h _ _ := by
    rw [weakEquivalences_under_iff]
    have h' : IsPullback t.right l.right r.right b.right := h.map (Under.forget S)
    exact IsRightProper.weakEquivalence_of_isPullback h'

end Over

end HomotopicalAlgebra
