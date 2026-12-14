/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Join
import TauCeti.Computability.RE

/-!
# A noncomputable subset of a computable set

Subset inclusion does not imply Turing reducibility: a subset of a computable set can be
noncomputable. The concrete example is the set `{2 * x | x ∈ K}` of doubles of the halting set
`K = (∅ : Set ℕ).jump`, which is a subset of the computable set of even numbers.

## Main statements

* `TauCeti.Examples.exists_subset_computablePred_not_computablePred`: there are sets `A ⊆ B` of
  naturals with `B` computable and `A` not computable.
-/

public section

namespace TauCeti.Examples

/-- **Subset inclusion does not imply Turing reducibility:** there are sets `A ⊆ B` of naturals
such that `B` is computable and `A` is not computable. -/
theorem exists_subset_computablePred_not_computablePred :
    ∃ A B : Set ℕ, A ⊆ B ∧ ComputablePred (· ∈ B) ∧ ¬ComputablePred (· ∈ A) :=
  ⟨(2 * ·) '' (∅ : Set ℕ).jump, {n : ℕ | Even n},
    (Set.image_subset_range _ _).trans (range_two_mul ℕ).subset,
    Set.computablePred_mem_setOf_even, fun h => (∅ : Set ℕ).not_computablePred_mem_jump <|
      ComputablePred.computable_of_oneOneReducible
        (Primrec.nat_double.to_comp.oneOneReducible_image (mul_right_injective₀ two_ne_zero)) h⟩

end TauCeti.Examples
