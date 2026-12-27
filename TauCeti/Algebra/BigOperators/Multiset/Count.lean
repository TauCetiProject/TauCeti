/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Sums of multiplicities over a multiset

For multisets `s` and `s'` with multiplicity functions `m` and `m'`, the sum
`∑_{a ∈ s} m'_a`, taken over the elements of `s` with repetition, is the inner product
`⟨m, m'⟩ = ∑_q m_q m'_q`. In particular `∑_{a ∈ s} m_a = ∑_q m_q²`, and the inequality
`2 ⟨m, m'⟩ ≤ ‖m‖² + ‖m'‖²` bounds the inner product by the squared norms.

## Main results

* `Multiset.sum_map_count_self`: `∑_{a ∈ s} m_a = ∑_q m_q²`.
* `Multiset.two_mul_sum_map_count_le`: `2 ∑_{a ∈ s} m'_a ≤ ∑_{a ∈ s} m_a + ∑_{a ∈ s'} m'_a`.
-/

public section

namespace Multiset

section DecidableEq

variable {α : Type*} [DecidableEq α]

/-- The sum `∑_{a ∈ s} m_a` of the multiplicities over the elements of `s` is the sum of the
squared multiplicities `∑_q m_q²`. -/
theorem sum_map_count_self (s : Multiset α) :
    (s.map fun a => count a s).sum = ∑ q ∈ s.toFinset, count q s ^ 2 := by
  simp [Finset.sum_multiset_map_count, sq]

/-- `2 ⟨m, m'⟩ ≤ ‖m‖² + ‖m'‖²` for the multiplicity functions `m` and `m'` of `s` and `s'`:
`2 ∑_{a ∈ s} m'_a ≤ ∑_{a ∈ s} m_a + ∑_{a ∈ s'} m'_a`. -/
theorem two_mul_sum_map_count_le (s s' : Multiset α) :
    2 * (s.map fun a => count a s').sum ≤
      (s.map fun a => count a s).sum + (s'.map fun a => count a s').sum := by
  set T := s.toFinset ∪ s'.toFinset
  -- Write each sum over the common support `T`.
  have h (u : Multiset α) (hu : u.toFinset ⊆ T) (f : α → ℕ) :
      (u.map f).sum = ∑ q ∈ T, count q u * f q := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset hu fun q _ hq => by
      simp [count_eq_zero.mpr (by simpa using hq)]]
    simp
  rw [h s Finset.subset_union_left, h s Finset.subset_union_left,
    h s' Finset.subset_union_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  nlinarith [sq_nonneg ((count q s : ℤ) - count q s')]

end DecidableEq

end Multiset
