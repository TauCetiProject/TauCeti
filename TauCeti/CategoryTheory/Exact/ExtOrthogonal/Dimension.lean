/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Opposite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Detection

/-!
# Dimension bounds from closure of Ext orthogonals

In a category with enough injectives, the right Ext orthogonal of a class in a
positive degree is closed under quotients exactly when that degree bounds the
projective dimensions of the class. It suffices to test quotients of injectives.
Passing to the opposite category gives the subobject criterion for injective dimension.

This generalizes the degree-one argument in C. M. Ringel,
[Iyama's finiteness theorem via strongly
quasi-hereditary algebras](https://arxiv.org/abs/0912.5001), Appendix A1.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Limits Opposite TauCeti

namespace CategoryTheory.ObjectProperty

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- A projective dimension bound gives quotient closure in the bounding degree. -/
theorem isClosedUnderQuotients_extRightOrthogonal_of_hasProjectiveDimensionLE
    (n : ℕ) (h : ∀ X, P X → HasProjectiveDimensionLE X n) :
    (P.extRightOrthogonal n).IsClosedUnderQuotients where
  prop_of_epi {Y Z} f _ hY := by
    refine extRightOrthogonal_prop_X₃_of_shortExact (kernelSequence_shortExact f) ?_ hY
    refine extRightOrthogonal_iff.2 ?_
    intro X hX e
    have := h X hX
    exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

/-- To bound projective dimensions by a positive degree, it suffices to test
vanishing in that degree against quotients of injectives. -/
theorem forall_hasProjectiveDimensionLE_iff_extRightOrthogonal_of_injective
    [EnoughInjectives C] (n : ℕ) :
    (∀ X, P X → HasProjectiveDimensionLE X (n + 1)) ↔
      ∀ ⦃I Y : C⦄ [Injective I] (p : I ⟶ Y) [Epi p], P.extRightOrthogonal (n + 1) Y := by
  constructor
  · intro h I Y _ p _
    have := P.isClosedUnderQuotients_extRightOrthogonal_of_hasProjectiveDimensionLE _ h
    exact (P.extRightOrthogonal _).prop_of_epi p (P.extRightOrthogonal_of_injective I n)
  · intro h X hX
    let := HasExt.standard Cᵒᵖ
    refine (hasInjectiveDimensionLE_op_iff X (n + 1)).mp ?_
    apply hasInjectiveDimensionLE_of_forall_exists_epi (n + 1)
    intro Y
    refine ⟨op (Injective.under Y.unop), (Injective.ι Y.unop).op, inferInstance, ?_⟩
    intro K i _
    have hK := (extLeftOrthogonal_op_iff.{w, max u v} (P := P) (Y := K.unop)
      (n := n + 1)).mpr (h i.unop)
    exact subsingleton_of_forall_eq 0 fun e ↦ extLeftOrthogonal_iff.mp hK (Y := op X) hX e

/-- Quotient closure of the right orthogonal in a positive degree detects
the corresponding uniform projective dimension bound. -/
theorem isClosedUnderQuotients_extRightOrthogonal_iff [EnoughInjectives C] (n : ℕ) :
    (P.extRightOrthogonal (n + 1)).IsClosedUnderQuotients ↔
      ∀ X, P X → HasProjectiveDimensionLE X (n + 1) := by
  refine ⟨fun h ↦ ?_, P.isClosedUnderQuotients_extRightOrthogonal_of_hasProjectiveDimensionLE _⟩
  rw [P.forall_hasProjectiveDimensionLE_iff_extRightOrthogonal_of_injective n]
  intro I Y _ p _
  exact (P.extRightOrthogonal _).prop_of_epi p (P.extRightOrthogonal_of_injective I n)

/-- Subobject closure of the left orthogonal in a positive degree detects
the corresponding uniform injective dimension bound. -/
theorem isClosedUnderSubobjects_extLeftOrthogonal_iff [EnoughProjectives C] (n : ℕ) :
    (P.extLeftOrthogonal (n + 1)).IsClosedUnderSubobjects ↔
      ∀ Y, P Y → HasInjectiveDimensionLE Y (n + 1) := by
  let := HasExt.standard Cᵒᵖ
  have he : (P.extLeftOrthogonal (n + 1)).op = P.op.extRightOrthogonal (n + 1) := by
    ext Z
    exact (extRightOrthogonal_op_iff.{w, max u v} (P := P) (Y := Z.unop)).symm
  rw [← isClosedUnderQuotients_op_iff, he, isClosedUnderQuotients_extRightOrthogonal_iff]
  exact ⟨fun h Y hY ↦ (hasProjectiveDimensionLE_op_iff Y _).mp (h (op Y) hY),
    fun h Z hZ ↦ (hasProjectiveDimensionLE_op_iff Z.unop _).mpr (h _ hZ)⟩

end CategoryTheory.ObjectProperty
