/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Data.Finset.Inversions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Nat.Choose.Basic

/-!
# Inversions of a set of indices

For a finite set `I` in a finite linear order, the inversions (`Finset.inversions`) of the word
`i ↦ decide (i ∈ I)` are the pairs `a < b` with `a ∈ I` and `b ∉ I`. This file computes their number
for `I` in `Fin n` from the size of `I` and the sum of its elements.

These are the exponents of `q` when the Gaussian binomial is written as a sum over sets
(`TauCeti.sum_powersetCard_pow_card_inversions`), and the numbers of free entries of the
unitriangular matrices `Finset.inversionUnipotent`.

## Main results

* `Finset.mem_univ_inversions_decide_mem`: the inversions of `i ↦ decide (i ∈ I)` are the pairs
  `a < b` with `a ∈ I` and `b ∉ I`.
* `Finset.two_mul_card_univ_inversions_decide_mem`: twice their number is
  `#I (n - #I) + ∑_{i ∈ I} (n - 1 - 2 i)`.
-/

public section

namespace Finset

-- High priority, so that `simp` uses this lemma and not `Finset.mem_inversions`, which leaves the
-- comparison `decide (p.2 ∈ I) < decide (p.1 ∈ I)`.
/-- The inversions of the word `i ↦ decide (i ∈ I)` are the pairs `a < b` with `a ∈ I` and
`b ∉ I`. -/
@[simp high]
theorem mem_univ_inversions_decide_mem {ι : Type*} [Fintype ι] [LinearOrder ι]
    {I : Finset ι} {p : ι × ι} :
    p ∈ univ.inversions (fun i ↦ decide (i ∈ I)) ↔ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I := by
  simp [Bool.lt_iff, and_comm]

/-- The number of inversions of the word `i ↦ decide (i ∈ I)` of a subset `I` of `Fin n`, that is,
of pairs `a < b` with `a ∈ I` and `b ∉ I`, is the sum of the numbers `n - 1 - a` of indices above
`a ∈ I`, minus the number of pairs inside `I`. -/
theorem card_univ_inversions_decide_mem_add_choose_two {n : ℕ} (I : Finset (Fin n)) :
    #(univ.inversions fun i ↦ decide (i ∈ I)) + (#I).choose 2 =
      ∑ a ∈ I, (n - 1 - (a : ℕ)) := by
  have hin : ({p ∈ I ×ˢ univ | p.1 < p.2 ∧ p.2 ∈ I} : Finset (Fin n × Fin n)) =
      {p ∈ I ×ˢ I | p.1 < p.2} := by grind
  have hout : ({p ∈ I ×ˢ univ | p.1 < p.2 ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) =
      univ.inversions fun i ↦ decide (i ∈ I) := by
    ext p
    rw [mem_univ_inversions_decide_mem]
    grind
  -- the pairs `a < b` with `a ∈ I` are split according to whether `b ∈ I`
  have hsplit := card_filter_add_card_filter_not (s := {p ∈ I ×ˢ (univ : Finset (Fin n)) |
    p.1 < p.2}) (fun p ↦ p.2 ∈ I)
  rw [filter_filter, filter_filter, hin, hout, card_product_filter_lt] at hsplit
  have hcard : #{p ∈ I ×ˢ (univ : Finset (Fin n)) | p.1 < p.2} = ∑ a ∈ I, (n - 1 - (a : ℕ)) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun a _ ↦ by rw [← card_filter, filter_lt_eq_Ioi, Fin.card_Ioi]
  omega

/-- Twice the number of inversions of the word `i ↦ decide (i ∈ I)` of a subset `I` of `Fin n`, that
is, of pairs `a < b` with `a ∈ I` and `b ∉ I`, is `#I (n - #I) + ∑_{i ∈ I} (n - 1 - 2 i)`. -/
theorem two_mul_card_univ_inversions_decide_mem {n : ℕ} (I : Finset (Fin n)) :
    2 * (#(univ.inversions fun i ↦ decide (i ∈ I)) : ℤ) =
      #I * (n - #I) + ∑ i ∈ I, ((n : ℤ) - 1 - 2 * i) := by
  have h := congrArg (Nat.cast (R := ℤ)) (card_univ_inversions_decide_mem_add_choose_two I)
  have hsum : ((∑ a ∈ I, (n - 1 - (a : ℕ)) : ℕ) : ℤ) = ∑ a ∈ I, ((n : ℤ) - 1 - a) := by
    push_cast
    exact sum_congr rfl fun a _ ↦ by omega
  have hchoose : (#I : ℤ) ^ 2 = #I + 2 * (#I).choose 2 := by
    exact_mod_cast Nat.sq_eq_add_two_mul_choose_two #I
  rw [hsum, Nat.cast_add, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linear_combination 2 * h + hchoose

end Finset
