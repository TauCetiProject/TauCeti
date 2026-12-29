/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Differences over the increasing pairs of `Fin n`

Summing the differences `f j - f i` over the pairs `i < j` of `Fin n` counts each value `f i` with
the coefficient `i - (n - 1 - i) = 2 i + 1 - n`: it is subtracted once for each of the `n - 1 - i`
indices above `i` and added once for each of the `i` indices below. For an increasing tuple this is
the sum of the positive differences (`Fin.sum_sum_max_sub_of_monotone`), and in the root system of
`GL_n` it is the pairing `⟨2ρ, μ⟩` of a coweight `μ` with twice the half-sum `ρ` of the positive
roots, written in the increasing convention.

For a monotone tuple `u` the maximum of `u i` and `u j` is the value at the larger index, so
summing `max (u i) (u j)` over all pairs counts each value `u i` with the coefficient `2 i + 1`
(`Fin.sum_sum_max_of_monotone`).
-/

public section

open Finset

namespace Fin

/-- Over the pairs `i < j` of `Fin n`, the differences `f j - f i` sum to
`∑ᵢ (2 i + 1 - n) • f i`. -/
theorem sum_sum_ite_lt_sub {G : Type*} [AddCommGroup G] {n : ℕ} (f : Fin n → G) :
    ∑ i, ∑ j, (if i < j then f j - f i else 0) = ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) • f i := by
  -- The value `f j` is added for each of the `j` indices below it.
  have hadd : ∑ i, ∑ j, (if i < j then f j else 0) = ∑ j : Fin n, (j : ℕ) • f j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, Finset.sum_const, filter_gt_eq_Iio, card_Iio]
  -- The value `f i` is subtracted for each of the `n - 1 - i` indices above it.
  have hsub : ∑ i, ∑ j, (if i < j then f i else 0) = ∑ i : Fin n, (n - 1 - i : ℕ) • f i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, Finset.sum_const, filter_lt_eq_Ioi, card_Ioi]
  have hsplit : ∑ i, ∑ j, (if i < j then f j - f i else 0) =
      ∑ i, ∑ j, (if i < j then f j else 0) - ∑ i, ∑ j, (if i < j then f i else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit, hadd, hsub, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
  congr 1
  have := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- For a monotone tuple `u` on `Fin n`, the positive differences `max (u j - u i) 0` over all pairs
`(i, j)` sum to `∑ᵢ (2 i + 1 - n) • u i`: only the pairs with `i < j` contribute. -/
theorem sum_sum_max_sub_of_monotone {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {u : Fin n → G} (hu : Monotone u) :
    ∑ i, ∑ j, max (u j - u i) 0 = ∑ i : Fin n, (2 * (i : ℤ) + 1 - n) • u i := by
  rw [← sum_sum_ite_lt_sub]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact max_eq_left (sub_nonneg.mpr (hu hij.le))
  · exact max_eq_right (sub_nonpos.mpr (hu (not_lt.mp hij)))

/-- For a monotone tuple `u` on `Fin n`, the maxima `max (u i) (u j)` over all pairs `(i, j)` sum to
`∑ᵢ (2 i + 1) • u i`: the value `u i` is the maximum for the `2 i + 1` pairs whose larger index
is `i`. -/
theorem sum_sum_max_of_monotone {M : Type*} [AddCommMonoid M] [LinearOrder M] {n : ℕ}
    {u : Fin n → M} (hu : Monotone u) :
    ∑ i, ∑ j, max (u i) (u j) = ∑ i : Fin n, (2 * (i : ℕ) + 1) • u i := by
  have hmax : ∀ i j, max (u i) (u j) = (if j ≤ i then u i else 0) + (if i < j then u j else 0) := by
    intro i j
    rcases le_or_gt j i with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero, max_eq_left (hu h)]
    · rw [ite_eq_right h.not_ge, ite_eq_left h, zero_add, max_eq_right (hu h.le)]
  -- The value `u i` is the maximum for the `i + 1` indices `j ≤ i`.
  have hle : ∑ i, ∑ j, (if j ≤ i then u i else 0) = ∑ i : Fin n, ((i : ℕ) + 1) • u i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, Finset.sum_const, filter_ge_eq_Iic, card_Iic]
  -- The value `u j` is the maximum for the `j` indices `i < j`.
  have hlt : ∑ i, ∑ j, (if i < j then u j else 0) = ∑ j : Fin n, (j : ℕ) • u j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, Finset.sum_const, filter_gt_eq_Iio, card_Iio]
  simp_rw [hmax, sum_add_distrib]
  rw [hle, hlt, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_nsmul]
  congr 1
  ring

end Fin
