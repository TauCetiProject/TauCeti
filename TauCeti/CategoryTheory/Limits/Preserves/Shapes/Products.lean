/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Product comparisons and preservation of coproducts

The product comparison for the identity functor is the identity morphism.

A functor preserves the colimit of a diagram that has no colimit, because there is no colimit
cocone to preserve. So a functor preserves all colimits of shape `Discrete J` as soon as it
preserves the coproducts of shape `J` that exist. This reduces a proof of coproduct preservation
to the case of an existing coproduct, where its cofan and the comparison map are available.

## Main results

* `CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_hasCoproduct`: a functor that
  preserves every existing coproduct of shape `J` preserves all colimits of shape `Discrete J`.
-/

public section

universe w v v' u u'

namespace CategoryTheory.Limits

/-- The canonical product comparison for the identity functor is the identity. -/
@[simp]
lemma piComparison_id {C : Type u} [Category.{v} C] {J : Type w} [HasProductsOfShape J C]
    (X : J → C) : piComparison (𝟭 C) X = 𝟙 _ := by
  apply Pi.hom_ext
  intro j
  exact (piComparison_comp_π (𝟭 C) X j).trans (Category.id_comp _).symm

/-- A functor preserves all coproducts of shape `Discrete J` once it preserves those that exist:
a missing coproduct has no colimit cocone to preserve. -/
lemma preservesColimitsOfShape_discrete_of_hasCoproduct {C : Type u'} [Category.{v'} C]
    {D : Type u} [Category.{v} D] {J : Type w} (F : C ⥤ D)
    (h : ∀ X : J → C, HasCoproduct X → PreservesColimit (Discrete.functor X) F) :
    PreservesColimitsOfShape (Discrete J) F := by
  have (X : J → C) : PreservesColimit (Discrete.functor X) F := by
    by_cases hX : HasCoproduct X
    · exact h X hX
    · exact ⟨fun hc ↦ (hX ⟨⟨_, hc⟩⟩).elim⟩
  exact preservesColimitsOfShape_of_discrete F

end CategoryTheory.Limits
