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

## Main results

* `TauCeti.abs_sub_sub_sum_range_le_of_forall_lt`: the bound on `G n - G 0 - ∑ k < n, g k` from
  the bounds on the increments.
* `TauCeti.lt_of_forall_sub_lt_mul`: the telescoping bound for a subadditive function and weights
  with partial sums at most `1`.
* `TauCeti.exists_sub_le_div`: some increment is at most the average increment.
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

/-- If `e i ≥ 0`, `μ (D (i + 1) - D i) ≤ e i` for all `i`, and `D` vanishes at `0` and at `2 N`,
then `|μ D N|` is at most the sum of `e i` over `i < 2 N`. -/
theorem abs_mul_le_sum_of_mul_sub_le {e D : ℕ → ℝ} {μ : ℝ} {N : ℕ} (hD0 : D 0 = 0)
    (hD2 : D (2 * N) = 0) (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, μ * (D (i + 1) - D i) ≤ e i) :
    |μ * D N| ≤ ∑ i ∈ Finset.range (2 * N), e i := by
  have h1 : μ * D N ≤ ∑ i ∈ Finset.range N, e i := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ he i
    rwa [← Finset.mul_sum, Finset.sum_range_sub, hD0, sub_zero] at h
  have h2 : -(μ * D N) ≤ ∑ i ∈ Finset.range N, e (N + i) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ he (N + i)
    simp only [add_assoc] at h
    rwa [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ D (N + i)), ← two_mul, hD2, add_zero,
      zero_sub, mul_neg] at h
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ he0 i
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ he0 (N + i)
  rw [two_mul, Finset.sum_range_add]
  exact abs_le.mpr ⟨neg_le.mp (h2.trans (le_add_of_nonneg_left h3)),
    h1.trans (le_add_of_nonneg_right h4)⟩

end TauCeti
