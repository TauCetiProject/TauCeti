/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.NatInt
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Differences over the increasing pairs of `Fin n`

Summing the differences `f j - f i` over the pairs `i < j` of `Fin n` counts each value `f i` with
the coefficient `i - (n - 1 - i) = 2 i + 1 - n`: it is subtracted once for each of the `n - 1 - i`
indices above `i` and added once for each of the `i` indices below. For an increasing tuple of
natural numbers this is the sum of the positive differences, and in the root system of `GL_n`
it is the pairing `⟨2ρ, μ⟩` of a coweight `μ` with twice the half-sum `ρ` of the positive roots,
written in the increasing convention.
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

end Fin
