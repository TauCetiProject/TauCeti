/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.Basic

/-!
# Cancelling a double sum against its transpose

A double sum `∑ j ∈ t, ∑ i ∈ s, ε i j • T i j` taken with the inner index first, and the double
sum `∑ i ∈ s, ∑ j ∈ t, ε' i j • T i j` of the same terms taken with the outer index first, cancel
when the unit signs `ε` and `ε'` are opposite at every pair of indices
(`Finset.sum_sum_units_smul_add_sum_sum_units_smul_eq_zero`). In sign-heavy computations such as
the Leibniz expansion of a composite of matrices, the two sums arise from different summands and
so come with their indices in opposite orders.
-/

public section

namespace Finset

/-- **A double sum cancels against its transpose with opposite signs.** Exchanging the order of
summation in the first sum turns the two sums into one, whose terms `ε i j • T i j` and
`ε' i j • T i j` cancel because `ε i j = -ε' i j`. -/
theorem sum_sum_units_smul_add_sum_sum_units_smul_eq_zero {α β R X : Type*} [Ring R]
    [AddCommGroup X] [Module R X] (s : Finset α) (t : Finset β) (T : α → β → X)
    (ε ε' : α → β → Rˣ) (hε : ∀ i ∈ s, ∀ j ∈ t, ε i j = -ε' i j) :
    ∑ j ∈ t, ∑ i ∈ s, ε i j • T i j + ∑ i ∈ s, ∑ j ∈ t, ε' i j • T i j = 0 := by
  rw [sum_comm (s := t), ← sum_add_distrib]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [← sum_add_distrib]
  exact sum_eq_zero fun j hj ↦ by rw [hε i hi j hj, Units.neg_smul, neg_add_cancel]

end Finset
