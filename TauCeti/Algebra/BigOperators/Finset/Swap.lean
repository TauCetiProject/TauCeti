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

For a point `k ∉ s` and `j ∈ insert k s`, transposing `j` with `k` and keeping the terms over `s`
leaves out exactly the term at `j`: adding `x j` back gives `∑ i ∈ insert k s, x i`
(`TauCeti.sum_swap_add`), and summing over `j`, each term is counted `#s` times
(`TauCeti.sum_sum_swap_eq_nsmul`). Both hold in any commutative monoid; for `s = range k` they
describe the leave-one-out sums of `k` of the terms `x 0, …, x k`.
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

/-- **Leaving one term out by a transposition.** For a point `k ∉ s` and `j ∈ insert k s`, the
terms over `s` permuted by the transposition of `j` and `k` are the terms over `insert k s` other
than `x j`, so adding `x j` to their sum gives `∑ i ∈ insert k s, x i`. -/
theorem sum_swap_add {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {s : Finset ι} {j k : ι}
    (hk : k ∉ s) (x : ι → M) (hj : j ∈ insert k s) :
    ∑ i ∈ s, x (Equiv.swap j k i) + x j = ∑ i ∈ insert k s, x i := by
  have h := Equiv.Perm.sum_comp (Equiv.swap j k) (insert k s) x fun a ha ↦ ?_
  · rwa [Finset.sum_insert hk, Equiv.swap_apply_right, add_comm] at h
  · rcases (Equiv.swap_apply_ne_self_iff.1 ha).2 with rfl | rfl
    · exact hj
    · exact Finset.mem_insert_self _ _

/-- Summing, over `j ∈ insert k s` with `k ∉ s`, the sums over `s` of the terms permuted by the
transposition of `j` and `k`, that is the sums of the terms over `insert k s` leaving out `x j`,
counts each `x i` exactly `#s` times. -/
theorem sum_sum_swap_eq_nsmul {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {s : Finset ι}
    {k : ι} (hk : k ∉ s) (x : ι → M) :
    ∑ j ∈ insert k s, ∑ i ∈ s, x (Equiv.swap j k i) = s.card • ∑ i ∈ insert k s, x i := by
  -- For fixed `i ∈ s`, the transposition moves `i` to `k` for `j = i` and fixes it otherwise.
  have h (i : ι) (hi : i ∈ s) :
      ∑ j ∈ insert k s, x (Equiv.swap j k i) = x k + s.card • x i := by
    have hik : i ≠ k := ne_of_mem_of_not_mem hi hk
    have hi' : i ∈ insert k s := Finset.mem_insert_of_mem hi
    rw [← Finset.add_sum_erase _ _ hi', Equiv.swap_apply_left,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hj).symm hik],
      Finset.sum_const, Finset.card_erase_of_mem hi', Finset.card_insert_of_notMem hk,
      Nat.add_sub_cancel]
  rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_nsmul, Finset.sum_insert hk, nsmul_add]

end TauCeti
