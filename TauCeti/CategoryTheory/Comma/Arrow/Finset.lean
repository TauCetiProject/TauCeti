/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.Data.Finset.Insert

/-!
# Smallness of arrows between finite subsets

The total arrow type of the inclusion category on `Finset I` and that of its opposite
are small in a given universe exactly when `I` is small in that universe. The reverse
inclusion case supplies the universe condition for products indexed by finite subsets
in the proof of Proposition 11.24 of Scholze's *Étale cohomology of diamonds*.
-/

public section

namespace CategoryTheory

universe u w

/-- The total arrow type of the inclusion category on finite subsets is small exactly
when the indexing type is small. -/
@[simp] theorem small_finset_arrow_inclusion_iff (I : Type u) :
    Small.{w} (Arrow (Finset I)) ↔ Small.{w} I := by
  constructor
  · intro h
    have : Small.{w} (Finset I) := small_of_small_arrow (Finset I)
    exact small_of_injective Finset.singleton_injective
  · intro h
    have : Small.{w} (Finset I) := small_of_injective Finset.coe_injective
    infer_instance

/-- The total arrow type of the reverse-inclusion category on finite subsets is small
exactly when the indexing type is small. In particular, the same criterion applies in
universe zero even when `I` belongs to a higher universe. -/
@[simp] theorem small_finset_arrow_iff (I : Type u) :
    Small.{w} (Arrow (Finset I)ᵒᵖ) ↔ Small.{w} I := by
  constructor
  · intro h
    have : Small.{w} (Finset I)ᵒᵖ := small_of_small_arrow (Finset I)ᵒᵖ
    exact small_of_injective (Opposite.op_injective.comp Finset.singleton_injective)
  · intro h
    have : Small.{w} (Finset I) := small_of_injective Finset.coe_injective
    infer_instance

example : Unique (Arrow (Finset Empty)ᵒᵖ) := by
  let X := Opposite.op (∅ : Finset Empty)
  refine ⟨⟨Arrow.mk (𝟙 X)⟩, fun f => ?_⟩
  have : Subsingleton (Finset Empty) := ⟨fun _ _ => Finset.ext fun x => x.elim⟩
  exact Arrow.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

example : Small.{0} (Arrow (Finset Empty)ᵒᵖ) :=
  (small_finset_arrow_iff Empty).mpr inferInstance

example : Small.{0} (Arrow (Finset ℕ)ᵒᵖ) :=
  (small_finset_arrow_iff ℕ).mpr inferInstance

example : ¬ Small.{0} (Arrow (Finset Type)ᵒᵖ) :=
  fun h => not_small_type ((small_finset_arrow_iff Type).mp h)

end CategoryTheory
