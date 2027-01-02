/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Bell.Finpartition
public import TauCeti.Order.Setoid.Partition.Sizes

/-!
# Equivalence relations counted by their block sizes

A multiset `m` of positive integers with sum `Nat.card α` is the size multiset `Setoid.sizes` of
exactly `Multiset.bell m` setoids on the finite type `α` (`Setoid.card_sizes`). This transports
`Finpartition.card_filter_map_card_parts_eq_bell` across `Finpartition.equivSetoid`. By
`Setoid.sizes_eq_iff` this is the size of each orbit of the relabelling action: under a
permutation-invariant law on the partitions of `α`, the probability that the block sizes are `m`
is `Multiset.bell m` times the probability of any one partition with these block sizes.

Since `Multiset.bell m` is positive, the size multisets are exactly the multisets of positive
integers with sum `Nat.card α` (`Setoid.exists_sizes_eq_iff`), and every partition of
`Nat.card α` is the `Setoid.sizesPartition` of a setoid on `α`
(`Setoid.sizesPartition_surjective`).

## Main statements

* `Setoid.card_sizes`: `Multiset.bell m` setoids on `α` have block sizes `m`, if `0 ∉ m` and
  `m.sum = Nat.card α`.
* `Setoid.exists_sizes_eq_iff`: the range of `Setoid.sizes`.
* `Setoid.exists_fin_sizes_eq_iff`: the multisets of positive integers are the size multisets of the
  partitions of the types `Fin n`.
* `Setoid.sizesPartition_surjective`: every partition of `Nat.card α` is a `sizesPartition`.
-/

public section

namespace Setoid

variable {α : Type*}

/-- **Partitions with given block sizes.** If `m` is a multiset of positive integers with sum
`Nat.card α`, then exactly `Multiset.bell m` setoids on `α` have the block sizes `m`. -/
theorem card_sizes [Finite α] {m : Multiset ℕ} (hm : 0 ∉ m) (hs : m.sum = Nat.card α) :
    Nat.card {p : Setoid α // p.sizes = m} = m.bell := by
  classical
  let _ := Fintype.ofFinite α
  rw [← Finpartition.card_filter_map_card_parts_eq_bell (Finset.univ : Finset α) hm
    (by rw [hs, Finset.card_univ, Nat.card_eq_fintype_card]), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Finpartition.equivSetoid.symm.toEquiv.subtypeEquiv fun p => by
    rw [sizes_def, OrderIso.coe_toEquiv, Finpartition.equivSetoid_symm_apply])

/-- A multiset is the size multiset of a partition of `α` exactly when its entries are positive
and add up to `Nat.card α`. -/
theorem exists_sizes_eq_iff [Finite α] {m : Multiset ℕ} :
    (∃ p : Setoid α, p.sizes = m) ↔ 0 ∉ m ∧ m.sum = Nat.card α := by
  refine ⟨fun ⟨p, hp⟩ => hp ▸ ⟨p.zero_notMem_sizes, p.sum_sizes⟩, fun ⟨hm, hs⟩ => ?_⟩
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 ((card_sizes hm hs).symm ▸ m.bell_pos)).1
  exact ⟨p, hp⟩

/-- A multiset is the size multiset of a partition of some `Fin n` exactly when its entries are
positive. -/
theorem exists_fin_sizes_eq_iff {m : Multiset ℕ} :
    (∃ (n : ℕ) (p : Setoid (Fin n)), p.sizes = m) ↔ 0 ∉ m := by
  simp [exists_sizes_eq_iff]

/-- Every partition of `Nat.card α` is the multiset of block sizes of a partition of `α`. -/
theorem sizesPartition_surjective [Finite α] :
    Function.Surjective (sizesPartition : Setoid α → (Nat.card α).Partition) := by
  intro q
  obtain ⟨p, hp⟩ := exists_sizes_eq_iff.2
    ⟨fun h => (q.parts_pos h).ne rfl, q.parts_sum⟩
  exact ⟨p, Nat.Partition.ext (p.sizesPartition_parts.trans hp)⟩

end Setoid
