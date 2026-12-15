/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Summing the errors of a sequence of increments

If the increments `G (k + 1) - G k` of a sequence `G` are each within `D` of a prescribed value
`g k` for `k < n`, then `G n - G 0` is within `n • D` of the sum `∑ k < n, g k`. The increments
telescope, and the errors add up by the triangle inequality.

Likewise, if a subadditive function `q` is small on each step `F (r + 1) - F r` of a sequence,
relative to weights `w r` whose partial sums are at most `1`, then it is small on the total
displacement `F (N + 1) - F 0`. This is how per-stage perturbation estimates, with weights such as
`2⁻⁽ʳ⁺¹⁾`, are combined into an estimate for the limit of the stages.

Finally, in a linearly ordered field, one of the `n` increments of a sequence is at most their
average `(G n - G 0) / n`, since they telescope to `G n - G 0`.

A sequence of integer partial sums with increments at most `1` cannot jump over a level: if it
reaches a level `a ≥ 0`, then it is exactly at `a` at some time.

## Main results

* `TauCeti.abs_sub_sub_sum_range_le_of_forall_lt`: the bound on `G n - G 0 - ∑ k < n, g k` from
  the bounds on the increments.
* `TauCeti.lt_of_forall_sub_lt_mul`: the telescoping bound for a subadditive function and weights
  with partial sums at most `1`.
* `TauCeti.exists_sub_le_div`: some increment is at most the average increment.
* `Finset.exists_sum_range_eq_of_exists_le`: integer partial sums with increments at most `1`
  that reach a level `a ≥ 0` are exactly at `a` at some time.
-/

public section

namespace TauCeti

/-- If the increments `G (k + 1) - G k` of a sequence are within `D` of `g k` for `k < n`, then
`G n - G 0` is within `n • D` of `∑ k ∈ range n, g k`. -/
theorem abs_sub_sub_sum_range_le_of_forall_lt {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {G g : ℕ → α} {D : α} {n : ℕ}
    (hstep : ∀ k < n, |G (k + 1) - G k - g k| ≤ D) :
    |G n - G 0 - ∑ k ∈ Finset.range n, g k| ≤ n • D := by
  have hbound := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
    hstep k (Finset.mem_range.1 hk))
  rwa [Finset.sum_sub_distrib, Finset.sum_range_sub G, Finset.sum_const, Finset.card_range]
    at hbound

/-- A telescoping bound. If a subadditive function `q` is small on each step `F (r + 1) - F r` of a
sequence, relative to weights `w r` summing to at most `1`, then it is small on the total
displacement `F (N + 1) - F 0`. -/
theorem lt_of_forall_sub_lt_mul {G : Type*} [AddCommGroup G] (q : G → ℝ)
    (hadd : ∀ a b, q (a + b) ≤ q a + q b) {t : ℝ} (ht : 0 < t) {w : ℕ → ℝ}
    (hw : ∀ N, ∑ r ∈ Finset.range N, w r ≤ 1) (F : ℕ → G) (N : ℕ)
    (h : ∀ r ≤ N, q (F (r + 1) - F r) < t * w r) : q (F (N + 1) - F 0) < t :=
  calc q (F (N + 1) - F 0) = q (∑ r ∈ Finset.range (N + 1), (F (r + 1) - F r)) := by
        rw [Finset.sum_range_sub]
    _ ≤ ∑ r ∈ Finset.range (N + 1), q (F (r + 1) - F r) :=
        Finset.le_sum_nonempty_of_subadditive _ hadd ⟨0, by simp⟩ _
    _ < ∑ r ∈ Finset.range (N + 1), t * w r :=
        Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun r hr ↦
          h r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ ≤ t := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right ht.le (hw _)

/-- **Some increment is at most the average.** Among the increments `G (j + 1) - G j` for `j < n`,
with `n ≠ 0`, one is at most `(G n - G 0) / n`. -/
theorem exists_sub_le_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (G : ℕ → α) {n : ℕ} (hn : n ≠ 0) :
    ∃ j < n, G (j + 1) - G j ≤ (G n - G 0) / n := by
  have hsum : ∑ j ∈ Finset.range n, (G (j + 1) - G j) ≤
      ∑ _j ∈ Finset.range n, (G n - G 0) / n := by
    simp [Finset.sum_range_sub G, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn : (n : α) ≠ 0)]
  obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hn) hsum
  exact ⟨j, Finset.mem_range.1 hj, hjle⟩

end TauCeti

namespace Finset

/-- A path with steps at most `1` that reaches a level `a ≥ 0` by time `i` is exactly at `a` at
some time `k ≤ i`. -/
theorem exists_sum_range_eq_of_exists_le {a : ℤ} (ha : 0 ≤ a) {x : ℕ → ℤ} (hx : ∀ i, x i ≤ 1)
    {i : ℕ} (h : ∃ k ≤ i, a ≤ ∑ j ∈ range k, x j) : ∃ k ≤ i, ∑ j ∈ range k, x j = a := by
  induction i with
  | zero =>
    obtain ⟨k, hk, hak⟩ := h
    obtain rfl : k = 0 := by omega
    rw [range_zero, sum_empty] at hak
    exact ⟨0, le_rfl, by rw [range_zero, sum_empty]; omega⟩
  | succ i ih =>
    by_cases hi : ∃ k ≤ i, a ≤ ∑ j ∈ range k, x j
    · obtain ⟨k, hk, hka⟩ := ih hi
      exact ⟨k, by omega, hka⟩
    · simp only [not_exists, not_and, not_le] at hi
      obtain ⟨k, hk, hak⟩ := h
      obtain rfl : k = i + 1 := by
        by_contra hne
        exact (hi k (by omega)).not_ge hak
      have hlt := hi i le_rfl
      refine ⟨i + 1, le_rfl, ?_⟩
      rw [sum_range_succ] at hak ⊢
      have := hx i
      omega

end Finset
