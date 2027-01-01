/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Initial sums of shifted sequences

Shifting a sequence of nonnegative terms to the right, with zeros in front, does not increase the
sum of its first `N` terms. `Finset.sum_range_sum_filter_tsub_le` states this for finitely many
sequences `b a`, shifted by different amounts `r a`. The sums `∑_{r a ≤ k} b a (k - r a)` are the
coefficients of the polynomial `∑ₐ t^{r a} Pₐ(t)`, as in the Morse–Bott inequalities, where `Pₐ` is
the Poincaré polynomial of a critical submanifold of index `r a`.
-/

public section

namespace Finset

/-- **Shifting sequences to the right does not increase their initial sums.** If the sequence `b a`
is shifted to the right by `r a`, for `a` in a finite set `s`, then the sum over the first `N` terms
of all the shifted sequences is at most the sum over the first `N` terms of the `b a`. -/
theorem sum_range_sum_filter_tsub_le {ι M : Type*} [AddCommMonoid M] [Preorder M]
    [CanonicallyOrderedAdd M] (s : Finset ι) (r : ι → ℕ) (b : ι → ℕ → M) (N : ℕ) :
    ∑ k ∈ range N, ∑ a ∈ s with r a ≤ k, b a (k - r a) ≤ ∑ k ∈ range N, ∑ a ∈ s, b a k := by
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := M)
  simp_rw [sum_filter]
  rw [sum_comm, sum_comm (t := s)]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← sum_filter, range_eq_Ico, Ico_filter_le_of_left_le (Nat.zero_le _), sum_Ico_eq_sum_range,
    ← range_eq_Ico]
  simp_rw [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

end Finset
