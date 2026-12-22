/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.BackwardDiff
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Order.Partition.Surjection

/-!
# Surjections are counted by Stirling numbers of the second kind

The surjections from an `n`-element type onto a `k`-element type number `k! S(n, k)`, where
`S(n, k) = Nat.stirlingSecond n k` is Mathlib's recursively defined Stirling number of the second
kind (`TauCeti.card_surjective_eq_factorial_mul_stirlingSecond`). By inclusion–exclusion they
also number `∑_{j ≤ k} (-1)^j C(k, j) (k - j)^n` (`TauCeti.card_surjective_eq_sum_choose`).

A surjection `α → β` is a partition of `α` into blocks together with a bijection from its blocks
to `β` (`Finpartition.labelledEquivSurjective`). A partition into `#β` blocks has `#β!` such
labellings and any other partition has none, and there are `S(#α, #β)` partitions of `α` into
`#β` blocks (`Finset.card_finpartition_filter_card_parts`). The alternating sum is the `k`-th
backward difference of `t ↦ t ^ n` at `k` (`bwdDiff_iter_eq_sum`), that is, its `k`-th forward
difference at `0`, which is `k! S(n, k)` (`fwdDiff_iter_pow_apply_zero`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9, the Twelvefold Way, entry 3, p. 75.
-/

public section

open Finset

namespace TauCeti

/-- **Counting surjections** (Stanley, §1.9, the Twelvefold Way, entry 3). The surjections from
an `n`-element type onto a `k`-element type number `k! S(n, k)`. -/
theorem card_surjective_eq_factorial_mul_stirlingSecond (α β : Type*) [Fintype α] [Fintype β] :
    Nat.card {f : α → β // Function.Surjective f} =
      (Fintype.card β).factorial * Nat.stirlingSecond (Fintype.card α) (Fintype.card β) := by
  classical
  -- A partition has `#β!` labellings of its blocks by `β` if it has `#β` blocks, and none
  -- otherwise.
  have h (P : Finpartition (univ : Finset α)) : Nat.card (P.parts ≃ β) =
      if #P.parts = Fintype.card β then (Fintype.card β).factorial else 0 := by
    split_ifs with hP
    · rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, hP])), Fintype.card_coe, hP]
    · rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun e ↦ hP (by rw [← Fintype.card_coe, Fintype.card_congr e])⟩
  rw [← Nat.card_congr Finpartition.labelledEquivSurjective, Nat.card_sigma,
    Fintype.sum_congr _ _ h, ← sum_filter, sum_const, smul_eq_mul, mul_comm,
    card_finpartition_filter_card_parts, card_univ]

/-- **Counting surjections by inclusion–exclusion** (Stanley, §1.9, the Twelvefold Way,
entry 3). The surjections from an `n`-element type onto a `k`-element type number
`∑_{j ≤ k} (-1)^j C(k, j) (k - j)^n`. -/
theorem card_surjective_eq_sum_choose (α β : Type*) [Fintype α] [Fintype β] :
    (Nat.card {f : α → β // Function.Surjective f} : ℤ) =
      ∑ j ∈ range (Fintype.card β + 1),
        (-1) ^ j * (Fintype.card β).choose j * ((Fintype.card β : ℤ) - j) ^ Fintype.card α := by
  have h := bwdDiff_iter_eq_sum 1 (fun t : ℤ ↦ t ^ Fintype.card α) (Fintype.card β)
    (Fintype.card β)
  rw [bwdDiff_iter_eq_fwdDiff_iter_sub, nsmul_one, sub_self, fwdDiff_iter_pow_apply_zero] at h
  rw [card_surjective_eq_factorial_mul_stirlingSecond, Nat.cast_mul, h]
  simp only [nsmul_one, zsmul_eq_mul, Int.cast_id]

end TauCeti
