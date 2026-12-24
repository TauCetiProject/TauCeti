/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-!
# Partial sums over lower intervals

The prefix sums `TauCeti.prefixSum k x` of a tuple `x` are sums over the lower intervals `Iic i` of
its index type. This file records this translation, the determination of a tuple by its sum and its
proper prefix sums, and the crossing of a level by the partial sums over a finite linear order.

## Main results

* `TauCeti.prefixSum_val_add_one_eq_sum_Iic`: the prefix sum of length `i + 1` is the sum over the
  indices up to `i`.
* `TauCeti.eq_of_sum_eq_of_forall_prefixSum_eq`: a tuple of length `n + 1` is determined by its sum
  and its prefix sums of lengths `1, …, n`.
* `TauCeti.exists_sum_Iio_le_and_lt_sum_Iic`: the partial sums over a finite linear order cross
  every nonnegative level below the total.
-/

public section

open Finset

namespace TauCeti

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

/-- The prefix sum of length `i + 1` is the sum over the indices up to `i`. -/
theorem prefixSum_val_add_one_eq_sum_Iic (x : Fin n → M) (i : Fin n) :
    prefixSum (i.val + 1) x = ∑ j ∈ Iic i, x j := by
  rw [prefixSum_def]
  congr 1
  ext j
  simp

/-- A tuple of length `n + 1` is determined by its sum and its prefix sums of lengths
`1, …, n`. -/
theorem eq_of_sum_eq_of_forall_prefixSum_eq [IsLeftCancelAdd M] {x y : Fin (n + 1) → M}
    (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ i : Fin n, prefixSum (i.val + 1) x = prefixSum (i.val + 1) y) : x = y := by
  refine eq_of_forall_prefixSum_eq fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k < n
    · exact h ⟨k, hk⟩
    · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega), hsum]

/-- **The partial sums cross every nonnegative level below the total.** If `0 ≤ s`
and `s` is less than the sum of `w` over a finite linear order, then some term `w t` takes the
partial sums from at most `s` to more than `s`. The terms need not be nonnegative. -/
theorem exists_sum_Iio_le_and_lt_sum_Iic {ι : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderBot ι] [LinearOrder M] {w : ι → M} {s : M}
    (hs : 0 ≤ s) (hs' : s < ∑ i, w i) : ∃ t, ∑ i ∈ Iio t, w i ≤ s ∧ s < ∑ i ∈ Iic t, w i := by
  have hne : (univ : Finset ι).Nonempty := nonempty_of_sum_ne_zero (hs.trans_lt hs').ne'
  obtain ⟨t, ht, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ι))
    {t | s < ∑ i ∈ Iic t, w i} ⟨univ.max' hne, by
      rwa [Set.mem_ofPred_eq, eq_univ_of_forall fun i ↦ mem_Iic.2 (le_max' _ i (mem_univ i))]⟩
  refine ⟨t, ?_, ht⟩
  obtain h | h := (Iio t).eq_empty_or_nonempty
  · simpa [h] using hs
  · -- the predecessor `m` of `t` does not cross the level
    have hm := mem_Iio.1 (max'_mem _ h)
    have hIio : Iio t = Iic ((Iio t).max' h) := ext fun i ↦
      ⟨fun hi ↦ mem_Iic.2 (le_max' _ i hi), fun hi ↦ mem_Iio.2 ((mem_Iic.1 hi).trans_lt hm)⟩
    rw [hIio]
    exact not_lt.1 fun h ↦ hmin _ h hm

end TauCeti
