/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# Summing after transposing two indices

`TauCeti.sum_swap_apply_add` compares `∑ k ∈ s, F k (Equiv.swap x y k)` with `∑ k ∈ s, F k k`:
away from `x` and `y` the two sums agree termwise, so they differ only in that the terms `F x x`
and `F y y` are replaced by `F x y` and `F y x`. The comparison is stated by adding the two
exchanged pairs to the two sides rather than by subtracting them, so that it holds in a monoid
without subtraction -- in particular over `ℕ`, where a weighted sum `∑ k ∈ s, f k * g k` is a
convenient numerical measure of an arrangement of labels.

For indices in `range (k + 1)`, transposing `j` with the last index `k` and keeping the first `k`
terms leaves out exactly the term at `j`: adding `x j` back gives `∑ i ∈ range (k + 1), x i`
(`TauCeti.sum_range_swap_add`), and summing over `j`, each term is counted `k` times
(`TauCeti.sum_sum_range_swap_eq_nsmul`). Both hold in any commutative monoid.
-/

public section

namespace TauCeti

/-- **Transposing two indices of a sum trades two diagonal terms for off-diagonal ones.** Every
term other than those at `x` and `y` is unchanged, so adding `F x x + F y y` to the transposed sum
gives the original sum with `F x y + F y x` added. -/
theorem sum_swap_apply_add {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (F : ι → ι → M)
    {s : Finset ι} {x y : ι} (hx : x ∈ s) (hy : y ∈ s) :
    (∑ k ∈ s, F k (Equiv.swap x y k)) + (F x x + F y y) =
      (∑ k ∈ s, F k k) + (F x y + F y x) := by
  obtain rfl | hne := eq_or_ne x y
  · simp
  have hy' : y ∈ s.erase x := Finset.mem_erase.2 ⟨hne.symm, hy⟩
  -- Split off the terms at `x` and `y`, for an arbitrary summand.
  have split (G : ι → M) : ∑ k ∈ s, G k = G x + (G y + ∑ k ∈ (s.erase x).erase y, G k) := by
    rw [Finset.add_sum_erase _ _ hy', Finset.add_sum_erase _ _ hx]
  -- Away from `x` and `y` the transposition acts trivially.
  have rest : ∑ k ∈ (s.erase x).erase y, F k (Equiv.swap x y k) =
      ∑ k ∈ (s.erase x).erase y, F k k :=
    Finset.sum_congr rfl fun k hk => by
      rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)]
  rw [split fun k => F k (Equiv.swap x y k), split fun k => F k k, rest,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  abel

/-- **Leaving one term out by a transposition.** For `j ≤ k`, the first `k` of the terms
`x 0, …, x k` permuted by the transposition of `j` and `k` are the terms other than `x j`, so adding
`x j` to their sum gives `∑ i ∈ range (k + 1), x i`. -/
theorem sum_range_swap_add {M : Type*} [AddCommMonoid M] (x : ℕ → M) {j k : ℕ}
    (hj : j ∈ Finset.range (k + 1)) :
    ∑ i ∈ Finset.range k, x (Equiv.swap j k i) + x j = ∑ i ∈ Finset.range (k + 1), x i := by
  have h := Equiv.Perm.sum_comp (Equiv.swap j k) (Finset.range (k + 1)) x fun a ha ↦ ?_
  · rwa [Finset.sum_range_succ, Equiv.swap_apply_right] at h
  · have := (Equiv.swap_apply_ne_self_iff.1 ha).2
    simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢
    omega

/-- Summing, over `j ≤ k`, the sums of the `k` of the terms `x 0, …, x k` that leave out `x j`
counts each `x i` exactly `k` times. -/
theorem sum_sum_range_swap_eq_nsmul {M : Type*} [AddCommMonoid M] (x : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range k, x (Equiv.swap j k i) =
      k • ∑ i ∈ Finset.range (k + 1), x i := by
  -- For fixed `i < k`, the transposition moves `i` to `k` for `j = i` and fixes it otherwise.
  have h (i : ℕ) (hi : i ∈ Finset.range k) :
      ∑ j ∈ Finset.range (k + 1), x (Equiv.swap j k i) = x k + k • x i := by
    have hik : i ≠ k := (Finset.mem_range.1 hi).ne
    have hi' : i ∈ Finset.range (k + 1) := Finset.range_subset_range.2 k.le_succ hi
    rw [← Finset.add_sum_erase _ _ hi', Equiv.swap_apply_left,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hj).symm hik],
      Finset.sum_const, Finset.card_erase_of_mem hi', Finset.card_range, Nat.add_sub_cancel]
  rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, Finset.sum_nsmul, Finset.sum_range_succ, nsmul_add, add_comm]

end TauCeti
