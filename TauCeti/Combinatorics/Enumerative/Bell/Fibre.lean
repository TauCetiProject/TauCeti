/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.Combinatorics.Enumerative.Bell.Finpartition
public import TauCeti.Order.Partition.Fibre

/-!
# Maps counted by their fibre sizes

Let `α` and `ι` be finite types with `n` and `m` elements, and let `μ` be a multiset of `k`
positive integers with sum `n`. The maps `α → ι` whose nonempty fibres have the sizes `μ` number
`m(m - 1)⋯(m - k + 1)` times `Multiset.bell μ`: such a map is a partition of `α` with block sizes
`μ`, of which there are `Multiset.bell μ`, together with an injection of its `k` blocks into `ι`.

Written out with the multiplicities `c j` of the sizes `j`, this is the number
`m(m - 1)⋯(m - k + 1) n! / ∏ⱼ ((j!)^(c j) (c j)!)` of maps with exactly `c j` fibres of size `j` for
every `j ≥ 1`, where `k = ∑ⱼ c j` and `n = ∑ⱼ j c j`. It refines the count `mⁿ` of all maps by the
profile of the map, as `Multiset.bell` refines the count of all set partitions by the block sizes.

The entries of `μ` must be positive: no map has `0` among its fibre sizes, while
`Multiset.bell {0} = 1`.

## Main statements

* `TauCeti.card_fibreSizes_eq_descFactorial_mul_bell`: the number of maps with fibre sizes `μ`,
  in terms of `Multiset.bell μ`.
* `TauCeti.card_fibreProfile_eq_descFactorial_mul_factorial_div`: the number of maps with exactly
  `c j` fibres of size `j` for every `j ≠ 0`, as a quotient of factorials.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9.
* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, §3.3, Theorem A, p. 134: the number of
  partitions of a set with given block sizes.
-/

public section

open Finset Nat

namespace TauCeti

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Maps with given fibre sizes.** If `μ` is a multiset of `k` positive integers with sum `#α`,
then the maps `α → ι` whose nonempty fibres have the sizes `μ` number `m(m - 1)⋯(m - k + 1)` times
`Multiset.bell μ`, where `m = #ι`. -/
theorem card_fibreSizes_eq_descFactorial_mul_bell {μ : Multiset ℕ} (hμ : 0 ∉ μ)
    (hs : μ.sum = Fintype.card α) :
    Nat.card {f : α → ι // fibreSizes f = μ} =
      (Fintype.card ι).descFactorial μ.card * μ.bell := by
  classical
  rw [card_fibreSizes_eq_descFactorial_mul_card,
    Finpartition.card_filter_map_card_parts_eq_bell univ hμ (hs.trans card_univ.symm)]

/-- **Maps with a given fibre profile.** Let `c` be a finitely supported sequence of natural
numbers with `c 0 = 0` and `∑ⱼ j c j = #α`, and let `k = ∑ⱼ c j` and `m = #ι`. Then the maps
`α → ι` with exactly `c j` fibres of size `j` for every `j ≠ 0` number
`m(m - 1)⋯(m - k + 1) (#α)! / ∏ⱼ ((j!)^(c j) (c j)!)`. -/
theorem card_fibreProfile_eq_descFactorial_mul_factorial_div {c : ℕ →₀ ℕ} (hc : c 0 = 0)
    (hs : (c.sum fun j k => j * k) = Fintype.card α) :
    Nat.card {f : α → ι // ∀ j ≠ 0, #{i | #{a | f a = i} = j} = c j} =
      (Fintype.card ι).descFactorial (c.sum fun _ k => k) *
        ((Fintype.card α)! / c.prod fun j k => j ! ^ k * k !) := by
  have h0 : 0 ∉ c.toMultiset := by simpa using hc
  have hsum : c.toMultiset.sum = Fintype.card α := by simp [← hs, mul_comm]
  have hbell : c.toMultiset.bell = (Fintype.card α)! / c.prod fun j k => j ! ^ k * k ! := by
    have herase : c.support.erase 0 = c.support := erase_eq_of_notMem (by simpa using hc)
    simp [Multiset.bell_eq, hsum, herase, prod_multiset_map_count, Finsupp.prod, prod_mul_distrib]
  have hcard : c.toMultiset.card = c.sum fun _ k => k := Finsupp.card_toMultiset c
  rw [← hbell, ← hcard, ← card_fibreSizes_eq_descFactorial_mul_bell h0 hsum]
  simp_rw [fibreSizes_eq_iff h0, Finsupp.count_toMultiset]

end TauCeti
