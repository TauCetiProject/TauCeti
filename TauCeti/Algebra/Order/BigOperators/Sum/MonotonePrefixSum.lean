/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Ring

/-!
# Prefix sums of a monotone tuple

For a monotone tuple `y₀ ≤ y₁ ≤ ⋯ ≤ yₙ₋₁` the prefix sum `TauCeti.prefixSum k y` is the sum of its
`k` smallest entries. The averages of the `k` smallest entries increase with `k`: for
`k ≤ l ≤ n`, `l (y₀ + ⋯ + yₖ₋₁) ≤ k (y₀ + ⋯ + yₗ₋₁)`
(`Monotone.nsmul_prefixSum_le_nsmul_prefixSum`). Hence, once the sum of the `k` smallest entries
is positive (or nonnegative, for `k ≠ 0`), so is the sum of the `l` smallest entries for every
`l ≥ k`, and it is at least the sum of the `k` smallest ones.

## Main results

* `Monotone.nsmul_prefixSum_le_nsmul_prefixSum`: the averages of the prefix sums increase.
* `Monotone.prefixSum_le_prefixSum`: a nonnegative prefix sum of nonzero length is at most every
  longer one.
* `Monotone.prefixSum_nonneg_of_le`, `Monotone.prefixSum_pos_of_le`: nonnegativity and positivity
  of a prefix sum pass to longer ones.
* `Monotone.mul_le_of_mul_prefixSum_le`: if the sum of the `k ≤ n` smallest entries is at least
  `β` times a positive total, then `β n ≤ k`.
-/

public section

open Finset TauCeti

namespace Monotone

variable {M : Type*} [AddCommMonoid M] {n k l : ℕ} {y : Fin n → M}

/-- The sum of the `k` smallest entries of a monotone tuple is at most `k` times any later
entry. -/
theorem prefixSum_le_nsmul [Preorder M] [IsOrderedAddMonoid M] (hy : Monotone y) {j : Fin n}
    (hk : k ≤ j) : prefixSum k y ≤ k • y j := by
  rw [prefixSum_eq_sum_castLE (hk.trans j.isLt.le)]
  refine (sum_le_card_nsmul univ _ (y j) fun i _ ↦ hy ?_).trans_eq (by simp)
  exact Fin.le_iff_val_le_val.2 (i.isLt.le.trans hk)

/-- **The averages of the prefix sums of a monotone tuple increase with the length**: for
`k ≤ l ≤ n`, `l (y₀ + ⋯ + yₖ₋₁) ≤ k (y₀ + ⋯ + yₗ₋₁)`. -/
theorem nsmul_prefixSum_le_nsmul_prefixSum [Preorder M] [IsOrderedAddMonoid M] (hy : Monotone y)
    (hkl : k ≤ l) (hl : l ≤ n) : l • prefixSum k y ≤ k • prefixSum l y := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    rw [succ_nsmul, prefixSum_succ hl, nsmul_add]
    exact add_le_add (ih (Nat.le_of_succ_le hl)) (hy.prefixSum_le_nsmul hkl)

/-- If the sum of the `k ≤ n` smallest entries of a monotone tuple is at least `β` times the total
sum, and the total sum is positive, then `β n ≤ k`. -/
theorem mul_le_of_mul_prefixSum_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {y : Fin n → R} (hy : Monotone y) (hk : k ≤ n) {β : R}
    (hpos : 0 < prefixSum n y) (h : β * prefixSum n y ≤ prefixSum k y) : β * n ≤ k := by
  have hav := hy.nsmul_prefixSum_le_nsmul_prefixSum hk le_rfl
  rw [nsmul_eq_mul, nsmul_eq_mul] at hav
  refine le_of_mul_le_mul_right ?_ hpos
  calc β * n * prefixSum n y = n * (β * prefixSum n y) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans hav

variable [LinearOrder M] [IsOrderedCancelAddMonoid M]

/-- A nonnegative prefix sum, of nonzero length, of a monotone tuple is at most every longer
prefix sum. -/
theorem prefixSum_le_prefixSum (hy : Monotone y) (hk : k ≠ 0) (h : 0 ≤ prefixSum k y)
    (hkl : k ≤ l) : prefixSum k y ≤ prefixSum l y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prefixSum_def]
  rw [← prefixSum_min k, ← prefixSum_min l]
  rw [← prefixSum_min k] at h
  have hk' : min k n ≠ 0 := by omega
  have hkl' : min k n ≤ min l n := by omega
  exact (nsmul_le_nsmul_iff_right hk').1 ((nsmul_le_nsmul_left h hkl').trans
    (hy.nsmul_prefixSum_le_nsmul_prefixSum hkl' (min_le_right l n)))

/-- If a prefix sum of nonzero length of a monotone tuple is nonnegative, so is every longer
one. -/
theorem prefixSum_nonneg_of_le (hy : Monotone y) (hk : k ≠ 0) (h : 0 ≤ prefixSum k y)
    (hkl : k ≤ l) : 0 ≤ prefixSum l y :=
  h.trans (hy.prefixSum_le_prefixSum hk h hkl)

/-- If a prefix sum of a monotone tuple is positive, so is every longer one. -/
theorem prefixSum_pos_of_le (hy : Monotone y) (h : 0 < prefixSum k y) (hkl : k ≤ l) :
    0 < prefixSum l y :=
  h.trans_le (hy.prefixSum_le_prefixSum (by rintro rfl; simp at h) h.le hkl)

end Monotone
