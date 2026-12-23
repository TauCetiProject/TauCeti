/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.Group.BackwardDiff
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Order.Partition.Fibre

/-!
# Maps by their number of values, and surjections, are counted by Stirling numbers

The maps from an `n`-element type to an `m`-element type with exactly `k` values number
`m(m - 1)⋯(m - k + 1) S(n, k)`, where `S(n, k) = Nat.stirlingSecond n k` is Mathlib's recursively
defined Stirling number of the second kind
(`TauCeti.card_ncard_range_eq_descFactorial_mul_stirlingSecond`). In particular the surjections
from an `n`-element type onto a `k`-element type number `k! S(n, k)`
(`TauCeti.card_surjective_eq_factorial_mul_stirlingSecond`). By inclusion–exclusion they
also number `∑_{j ≤ k} (-1)^j C(k, j) (k - j)^n` (`TauCeti.card_surjective_eq_sum_choose`).

A map `α → β` is a partition of `α` into blocks, its nonempty fibres, together with an injection of
its blocks into `β` (`Finpartition.labelledEquivMap`), and it has as many values as blocks. A
partition into `k` blocks has `m(m - 1)⋯(m - k + 1)` such injections, and there are `S(#α, k)`
partitions of `α` into `k` blocks (`Finset.card_finpartition_filter_card_parts`). The
alternating sum is the `k`-th backward difference of `t ↦ t ^ n` at `k` (`bwdDiff_iter_eq_sum`),
that is, its `k`-th forward difference at `0`, which is `k! S(n, k)`
(`fwdDiff_iter_pow_apply_zero`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9, the Twelvefold Way, entry 3, p. 75, and (1.96), p. 83.
-/

public section

open Finset

namespace TauCeti

/-- **Counting maps by their number of values** (Stanley, §1.9, (1.96)). The maps from an
`n`-element type to an `m`-element type with exactly `k` values number
`m(m - 1)⋯(m - k + 1) S(n, k)`. -/
theorem card_ncard_range_eq_descFactorial_mul_stirlingSecond (α β : Type*) [Fintype α]
    [Fintype β] (k : ℕ) :
    Nat.card {f : α → β // (Set.range f).ncard = k} =
      (Fintype.card β).descFactorial k * Nat.stirlingSecond (Fintype.card α) k := by
  classical
  simp_rw [← card_parts_fibrePartition]
  rw [card_fibrePartition_eq_descFactorial_mul_card (fun P => #P.parts = k) fun _ => id,
    card_finpartition_filter_card_parts, card_univ]

/-- **Counting surjections** (Stanley, §1.9, the Twelvefold Way, entry 3). The surjections from
an `n`-element type onto a `k`-element type number `k! S(n, k)`. -/
theorem card_surjective_eq_factorial_mul_stirlingSecond (α β : Type*) [Fintype α] [Fintype β] :
    Nat.card {f : α → β // Function.Surjective f} =
      (Fintype.card β).factorial * Nat.stirlingSecond (Fintype.card α) (Fintype.card β) := by
  -- A map is surjective exactly when it has `#β` values.
  have h (f : α → β) : Function.Surjective f ↔ (Set.range f).ncard = Fintype.card β := by
    rw [← Set.range_eq_univ, ← Nat.card_eq_fintype_card, Set.eq_univ_iff_ncard]
  simp_rw [h]
  rw [card_ncard_range_eq_descFactorial_mul_stirlingSecond, Nat.descFactorial_self]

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
