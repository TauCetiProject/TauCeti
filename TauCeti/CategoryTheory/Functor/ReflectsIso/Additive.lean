/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity detected by a jointly faithful family

Let `Fᵢ : D ⥤ Eᵢ` be additive functors between preadditive categories which are jointly faithful.
A functor `A` to `D` from a preadditive category is additive if every composite `A ⋙ Fᵢ` is. For a
single faithful functor this is Mathlib's `CategoryTheory.Functor.additive_of_comp_faithful`.

## Main results

* `CategoryTheory.JointlyFaithful.additive_of_comp`: a functor is additive if its composites with a
  jointly faithful family of additive functors are.

## References

The proof is adapted from `Functor.additive_of_comp_faithful` in Mathlib by Adam Topaz and
Kim Morrison.
-/

public section

namespace CategoryTheory.JointlyFaithful

variable {C D I : Type*} {E : I → Type*} [Category* C] [Category* D] [∀ i, Category* (E i)]
  [Preadditive C] [Preadditive D] [∀ i, Preadditive (E i)] {F : ∀ i, D ⥤ E i}

/-- A functor `A` between preadditive categories is additive if the composites `A ⋙ F i` with a
jointly faithful family of additive functors `F i` to preadditive categories are additive. -/
lemma additive_of_comp (hF : JointlyFaithful F) (A : C ⥤ D) [∀ i, (F i).Additive]
    [∀ i, (A ⋙ F i).Additive] : A.Additive where
  map_add {_ _ φ ψ} := hF.map_injective fun i ↦ by
    rw [← Functor.comp_map, (F i).map_add, (A ⋙ F i).map_add, Functor.comp_map, Functor.comp_map]

end CategoryTheory.JointlyFaithful
