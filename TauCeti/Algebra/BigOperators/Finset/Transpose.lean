/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Cancelling a double sum against its transpose

A double sum `∑ j ∈ t, ∑ i ∈ s, f i j` taken with the inner index first, and a double sum
`∑ i ∈ s, ∑ j ∈ t, g i j` taken with the outer index first, cancel when their terms cancel
pairwise, `f i j + g i j = 0` (`Finset.sum_sum_add_sum_sum_eq_zero`). In sign-heavy computations
such as the Leibniz expansion of a composite of matrices, the two sums arise from different
summands, so they come with their indices in opposite orders and with opposite signs.
-/

public section

namespace Finset

/-- **A double sum cancels against its transpose when the terms cancel pairwise.** Exchanging
the order of summation in the first sum turns the two sums into one, whose terms `f i j + g i j`
vanish. -/
theorem sum_sum_add_sum_sum_eq_zero {α β X : Type*} [AddCommMonoid X] (s : Finset α)
    (t : Finset β) (f g : α → β → X) (h : ∀ i ∈ s, ∀ j ∈ t, f i j + g i j = 0) :
    ∑ j ∈ t, ∑ i ∈ s, f i j + ∑ i ∈ s, ∑ j ∈ t, g i j = 0 := by
  rw [sum_comm (s := t), ← sum_add_distrib]
  exact sum_eq_zero fun i hi ↦ by rw [← sum_add_distrib]; exact sum_eq_zero (h i hi)

end Finset
