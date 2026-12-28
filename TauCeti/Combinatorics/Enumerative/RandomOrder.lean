/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Finset.Basic

/-!
# Positions in a uniformly random order

Order a finite type `X` uniformly at random, that is, choose one of its `(card X)!` numberings
(Mathlib's `Numbering`) uniformly. For a finset `s` and an element `x ∈ s`, the number of elements
of `s` that come after `x` is uniformly distributed on `{0, …, #s - 1}`. This is stated by counting
numberings: `#s` times the sum of `g #{y ∈ s | f x < f y}` over all numberings `f` is `(card X)!`
times the sum of `g j` over `j < #s` (`Numbering.card_nsmul_sum_card_filter_lt`).

The consequence proved here is a selection principle. Suppose that every `x : X` has at least `a`
neighbours, elements of a finset `N x` not containing `x`, and that `x` has the cost `m - d`,
truncated at `0`, when `d` of its neighbours come after it. In a random order the expected cost of
`x` is at most `m (m + 1) / (2 (a + 1))`, so in some order the total cost is at most `card X` times
this number (`Numbering.exists_sum_sub_card_filter_lt_le`). The bound is smaller than the trivial
bound `m * card X` by a factor of about `2 a / m`, and it comes from the exact law of the number of
later neighbours, without a variance estimate.

## Main results

* `Numbering.card_nsmul_sum_card_filter_lt`: the position of an element in a finset is uniformly
  distributed over all numberings.
* `Numbering.exists_sum_sub_card_filter_lt_le`: some numbering has small total cost.
-/

public section

open Finset Fintype

namespace Numbering

variable {X : Type*} [Fintype X]

/-- The sum `m + (m - 1) + ⋯` with any number of terms, truncated at `0`, is at most
`m (m + 1) / 2`. -/
private theorem sum_range_sub_le_choose_two (n m : ℕ) :
    ∑ j ∈ range n, (m - j) ≤ (m + 1).choose 2 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right, Nat.add_comm]
      simpa using ih m

/-- **The position of an element in a random order is uniform.** For `x ∈ s`, among all numberings
`f` of `X` the number of elements of `s` that come after `x` takes each of the values `0, …, #s - 1`
equally often. In terms of sums, `#s` times the sum of `g #{y ∈ s | f x < f y}` over all numberings
is `(card X)!` times the sum of `g j` over `j < #s`. -/
theorem card_nsmul_sum_card_filter_lt [DecidableEq X] {M : Type*} [AddCommMonoid M]
    {s : Finset X} {x : X} (hx : x ∈ s) (g : ℕ → M) :
    #s • ∑ f : Numbering X, g #{y ∈ s | f x < f y} =
      (card X).factorial • ∑ j ∈ range #s, g j := by
  -- Exchanging `x` with another element `z` of `s` permutes the numberings and preserves `s`.
  have hswap (z : X) (hz : z ∈ s) : ∑ f : Numbering X, g #{y ∈ s | f z < f y} =
      ∑ f : Numbering X, g #{y ∈ s | f x < f y} := by
    have hs (y : X) : Equiv.swap x z y ∈ s ↔ y ∈ s := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    refine Fintype.sum_equiv ((Equiv.swap x z).equivCongr (Equiv.refl _)) _ _ fun f ↦ ?_
    refine congrArg g (card_equiv (Equiv.swap x z) fun y ↦ ?_)
    simp [hs]
  -- For a fixed numbering, the positions of the elements of `s` are `0, …, #s - 1`.
  have hpos (f : Numbering X) :
      ∑ z ∈ s, g #{y ∈ s | f z < f y} = ∑ j ∈ range #s, g j :=
    sum_bij (fun z _ ↦ #{y ∈ s | f z < f y})
      (fun _ hz ↦ mem_range.2 (card_filter_apply_lt_lt_card hz))
      (fun _ hz _ hw h ↦ injOn_card_filter_apply_lt f.injective.injOn hz hw h)
      (fun _ hj ↦ by simpa using exists_card_filter_apply_lt_eq f.injective.injOn (mem_range.1 hj))
      fun _ _ ↦ rfl
  rw [← sum_const, ← sum_congr rfl hswap, sum_comm, sum_congr rfl fun f _ ↦ hpos f, sum_const,
    card_univ, card_numbering]

/-- **An order in which most elements have many later neighbours.** Let every `x : X` have at least
`a` neighbours, the elements of a finset `N x` not containing `x`. Then `X` has a numbering for
which the sum over `x` of the defects `m - #{y ∈ N x | f x < f y}`, truncated at `0`, is at most
`card X * (m * (m + 1) / 2) / (a + 1)`, a bound for the mean of this sum over all numberings. -/
theorem exists_sum_sub_card_filter_lt_le {N : X → Finset X} {a : ℕ} (hN : ∀ x, x ∉ N x)
    (ha : ∀ x, a ≤ #(N x)) (m : ℕ) :
    ∃ f : Numbering X,
      (a + 1) * ∑ x, (m - #{y ∈ N x | f x < f y}) ≤ card X * (m + 1).choose 2 := by
  classical
  -- For each `x`, sum over all numberings; `x` itself does not come after `x`.
  have hx (x : X) : (a + 1) * ∑ f : Numbering X, (m - #{y ∈ N x | f x < f y}) ≤
      (card X).factorial * (m + 1).choose 2 := by
    have h := card_nsmul_sum_card_filter_lt (mem_insert_self x (N x)) (m - ·)
    simp only [filter_insert, lt_irrefl, ite_false, card_insert_of_notMem (hN x),
      Nat.nsmul_eq_mul] at h
    calc _ ≤ (#(N x) + 1) * ∑ f : Numbering X, (m - #{y ∈ N x | f x < f y}) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ (ha x))
      _ ≤ _ := h.trans_le (Nat.mul_le_mul_left _ (sum_range_sub_le_choose_two _ m))
  -- The mean over all numberings is small, so some numbering is good.
  have : Nonempty (Numbering X) := ⟨equivFin X⟩
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le (s := univ)
    (f := fun f : Numbering X ↦ (a + 1) * ∑ x, (m - #{y ∈ N x | f x < f y}))
    (g := fun _ ↦ card X * (m + 1).choose 2) univ_nonempty (by
      rw [← mul_sum, sum_comm, mul_sum, sum_const, card_univ, card_numbering, Nat.nsmul_eq_mul]
      refine (sum_le_card_nsmul _ _ _ fun x _ ↦ hx x).trans_eq ?_
      rw [card_univ, Nat.nsmul_eq_mul, mul_left_comm])
  exact ⟨f, hf⟩

end Numbering
