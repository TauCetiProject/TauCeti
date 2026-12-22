/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Summation by parts with truncated subtraction

In a canonically ordered additive monoid with truncated subtraction, such as `ℕ`, `ℝ≥0` or
`ℝ≥0∞`, monotone sequences telescope (`Monotone.add_sum_range_tsub`), and in a canonically ordered
semiring, not necessarily commutative or associative, they can be summed by parts
(`Monotone.sum_range_mul_tsub_eq`): weighting the increments of `a` by the later values of `v` is
the same as weighting the tails `a n - a i` by the increments of `v`. Mathlib's
`Finset.sum_range_by_parts` needs a ring, and its telescoping lemma `Finset.sum_range_tsub` needs
additive cancellation, which `ℝ≥0∞` lacks; the identities here hold in `ℝ≥0∞` without any
finiteness assumption. They trade increments of an increasing process for its tails, as in
Garsia's lemma for increasing predictable processes.
-/

public section

open Finset

variable {α : Type*}

/-- Telescoping a monotone sequence with truncated subtraction: `v 0` together with the
successive increments of `v` below `n` adds up to `v n`. -/
theorem Monotone.add_sum_range_tsub [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α]
    [Sub α] [OrderedSub α] {v : ℕ → α} (hv : Monotone v) (n : ℕ) :
    v 0 + ∑ i ∈ range n, (v (i + 1) - v i) = v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← add_assoc, ih, add_tsub_cancel_of_le (hv n.le_succ)]

/-- **Summation by parts with truncated subtraction.** For monotone sequences `v` and `a` in a
canonically ordered semiring, not necessarily commutative or associative, weighting the increments
of `a` by the later values of `v` is the same as weighting the tails `a n - a i` by the increments
of `v`, together with `v 0` times the whole increment `a n - a 0`. -/
theorem Monotone.sum_range_mul_tsub_eq [NonUnitalNonAssocSemiring α] [PartialOrder α]
    [CanonicallyOrderedAdd α] [Sub α] [OrderedSub α] {v a : ℕ → α} (hv : Monotone v)
    (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ range n, v (j + 1) * (a (j + 1) - a j) =
      v 0 * (a n - a 0) + ∑ i ∈ range n, (v (i + 1) - v i) * (a n - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit (i : ℕ) (hi : i ≤ n) : a (n + 1) - a i = (a n - a i) + (a (n + 1) - a n) := by
      rw [← tsub_add_tsub_cancel (ha n.le_succ) (ha hi), add_comm]
    have htail : ∑ i ∈ range n, (v (i + 1) - v i) * (a (n + 1) - a i) =
        ∑ i ∈ range n, (v (i + 1) - v i) * (a n - a i) +
          (∑ i ∈ range n, (v (i + 1) - v i)) * (a (n + 1) - a n) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i hi ↦ by rw [hsplit i (by grind), mul_add]
    have hv' := hv.add_sum_range_tsub (n + 1)
    rw [sum_range_succ] at hv'
    have hlast : v (n + 1) * (a (n + 1) - a n) =
        (v 0 + (∑ i ∈ range n, (v (i + 1) - v i) + (v (n + 1) - v n))) *
          (a (n + 1) - a n) := by
      rw [hv']
    rw [sum_range_succ, ih, hlast, sum_range_succ, htail, hsplit 0 (Nat.zero_le n)]
    simp only [add_mul, mul_add]
    abel
