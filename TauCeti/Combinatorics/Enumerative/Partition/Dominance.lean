/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Data.List.Lex

/-!
# Dominance order on partitions

This file defines dominance of partitions of a fixed natural number by comparing all partial
sums of their decreasingly sorted parts. It proves that dominance is a partial order and that
dominance implies the corresponding lexicographic comparison, strictly for strict dominance.

The dominance order is the triangular order governing Kostka numbers and the occurrence of
Specht modules in permutation modules.

Adding a part `1` to a partition (`Nat.Partition.addOne`) appends `1` to its sorted parts
(`Nat.Partition.sort_parts_addOne`), and it is monotone for the lexicographic order relative to
adding a box to the last row (`Nat.Partition.lex_lt_addOne`).

The lexicographic linear order and the dominance partial order on `n.Partition` are provided as
scoped instances, activated by `open scoped TauCeti.PartitionLex` and
`open scoped TauCeti.DominanceOrder` respectively.

## References

* [Mathlib PR #42725](https://github.com/leanprover-community/mathlib4/pull/42725)
  (Kim Morrison) — the draft upstream adaptation of this file; the ℕ-indexed definition of
  `Nat.Partition.Dominates` and the `Fin`-indexed decidability characterization follow the form
  prepared for that PR.
-/

public section

namespace TauCeti.PartitionLex

/-- The lexicographic linear order on partitions, obtained from their decreasingly sorted parts.
Activate it with `open scoped TauCeti.PartitionLex`. -/
scoped instance partitionLinearOrder {n : ℕ} : LinearOrder n.Partition :=
  LinearOrder.lift' (fun μ => μ.parts.sort (· ≥ ·)) Nat.Partition.sort_parts_injective

/-- Partition comparison in the lexicographic order is comparison of the decreasingly sorted
parts. -/
@[simp]
theorem partition_lt_iff {n : ℕ} {μ ν : n.Partition} :
    @LT.lt n.Partition partitionLinearOrder.toLT μ ν ↔
      μ.parts.sort (· ≥ ·) < ν.parts.sort (· ≥ ·) :=
  Iff.rfl

/-- Partition comparison in the non-strict lexicographic order is comparison of the decreasingly
sorted parts. -/
@[simp]
theorem partition_le_iff {n : ℕ} {μ ν : n.Partition} :
    @LE.le n.Partition partitionLinearOrder.toLE μ ν ↔
      μ.parts.sort (· ≥ ·) ≤ ν.parts.sort (· ≥ ·) :=
  Iff.rfl

end TauCeti.PartitionLex

namespace Nat.Partition

/-- A partition `μ` dominates a partition `ν` when every partial sum of the decreasingly
sorted parts of `μ` is at least the corresponding partial sum of `ν`.

The definition quantifies over all of `ℕ`, following the form prepared for
[Mathlib PR #42725](https://github.com/leanprover-community/mathlib4/pull/42725); use
`dominates_iff` to unfold it outside this module and `dominates_iff_forall_fin` to reduce
to the first `n + 1` partial sums. -/
def Dominates {n : ℕ} (μ ν : n.Partition) : Prop :=
  ∀ k : ℕ,
    ((ν.parts.sort (· ≥ ·)).take k).sum ≤ ((μ.parts.sort (· ≥ ·)).take k).sum

/-- The defining partial-sum characterization of dominance. -/
theorem dominates_iff {n : ℕ} {μ ν : n.Partition} :
    μ.Dominates ν ↔
      ∀ k : ℕ,
        ((ν.parts.sort (· ≥ ·)).take k).sum ≤
          ((μ.parts.sort (· ≥ ·)).take k).sum :=
  Iff.rfl

/-- Partial sums of sorted parts of partitions of `n` agree from index `n` on, so dominance is
determined by the first `n + 1` partial sums. In particular it is decidable. -/
theorem dominates_iff_forall_fin {n : ℕ} {μ ν : n.Partition} :
    μ.Dominates ν ↔
      ∀ k : Fin (n + 1),
        ((ν.parts.sort (· ≥ ·)).take k).sum ≤
          ((μ.parts.sort (· ≥ ·)).take k).sum := by
  refine ⟨fun h k => h k, fun h k => ?_⟩
  rcases le_or_gt k n with hk | hk
  · exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · have hlen (ξ : n.Partition) : (ξ.parts.sort (· ≥ ·)).length ≤ k :=
      ((Multiset.length_sort _).trans_le ξ.card_parts_le).trans hk.le
    rw [List.take_of_length_le (hlen ν), List.take_of_length_le (hlen μ), sum_sort_parts,
      sum_sort_parts]

instance {n : ℕ} (μ ν : n.Partition) : Decidable (μ.Dominates ν) :=
  decidable_of_iff _ dominates_iff_forall_fin.symm

/-- Every partition dominates itself. -/
@[simp, refl]
theorem dominates_refl {n : ℕ} (μ : n.Partition) : μ.Dominates μ :=
  fun _ => le_rfl

/-- Dominance is transitive. -/
@[trans]
theorem Dominates.trans {n : ℕ} {μ ν ξ : n.Partition}
    (hμν : μ.Dominates ν) (hνξ : ν.Dominates ξ) : μ.Dominates ξ :=
  fun k => (hνξ k).trans (hμν k)

private theorem lex_lt_of_dominates_of_ne {n : ℕ} {μ ν : n.Partition}
    (hdom : μ.Dominates ν) (hne : μ ≠ ν) :
    ν.parts.sort (· ≥ ·) < μ.parts.sort (· ≥ ·) :=
  List.lex_lt_of_sum_take_le (fun _ hi => ν.parts_pos ((Multiset.mem_sort _).mp hi)) hdom
    (sort_parts_injective.ne hne)

/-- Dominance is antisymmetric. -/
theorem Dominates.antisymm {n : ℕ} {μ ν : n.Partition}
    (hμν : μ.Dominates ν) (hνμ : ν.Dominates μ) : μ = ν := by
  by_contra hne
  exact (lex_lt_of_dominates_of_ne hμν hne).asymm (lex_lt_of_dominates_of_ne hνμ (Ne.symm hne))

end Nat.Partition

namespace TauCeti.DominanceOrder

/-- The dominance partial order on partitions, oriented so that `ν ≤ μ` means that `μ`
dominates `ν`. Activate it with `open scoped TauCeti.DominanceOrder`. -/
scoped instance partitionPartialOrder {n : ℕ} : PartialOrder n.Partition where
  le μ ν := ν.Dominates μ
  le_refl μ := Nat.Partition.dominates_refl μ
  le_trans _ _ _ hμν hνξ := hνξ.trans hμν
  le_antisymm _ _ hμν hνμ := hνμ.antisymm hμν

/-- Partition comparison in the dominance order is dominance in the reverse direction. -/
@[simp]
theorem partition_le_iff {n : ℕ} {μ ν : n.Partition} :
    @LE.le n.Partition partitionPartialOrder.toLE μ ν ↔ ν.Dominates μ :=
  Iff.rfl

/-- Strict partition comparison in the dominance order is strict dominance in the reverse
direction. -/
@[simp]
theorem partition_lt_iff {n : ℕ} {μ ν : n.Partition} :
    @LT.lt n.Partition partitionPartialOrder.toLT μ ν ↔ ν.Dominates μ ∧ μ ≠ ν := by
  let := partitionPartialOrder (n := n)
  exact lt_iff_le_and_ne.trans (and_congr partition_le_iff Iff.rfl)

end TauCeti.DominanceOrder

namespace Nat.Partition

/-- Strict dominance is the strict relation of the dominance partial order. -/
def StrictlyDominates {n : ℕ} (μ ν : n.Partition) : Prop :=
  TauCeti.DominanceOrder.partitionPartialOrder.lt ν μ

/-- Strict dominance is dominance between unequal partitions. -/
@[simp]
theorem strictlyDominates_iff {n : ℕ} {μ ν : n.Partition} :
    μ.StrictlyDominates ν ↔ μ.Dominates ν ∧ μ ≠ ν :=
  TauCeti.DominanceOrder.partition_lt_iff.trans (and_congr Iff.rfl ne_comm)

/-- Strict dominance is a strict order on partitions, inherited from the dominance partial
order. -/
instance {n : ℕ} : IsStrictOrder n.Partition StrictlyDominates :=
  letI := TauCeti.DominanceOrder.partitionPartialOrder (n := n)
  inferInstanceAs (IsStrictOrder n.Partition (Function.swap (· < ·)))

instance {n : ℕ} (μ ν : n.Partition) : Decidable (μ.StrictlyDominates ν) :=
  decidable_of_iff _ strictlyDominates_iff.symm

open scoped TauCeti.PartitionLex

/-- Strict dominance refines the lexicographic linear order on partitions. -/
theorem lex_lt_of_strictlyDominates {n : ℕ} {μ ν : n.Partition}
    (h : μ.StrictlyDominates ν) : ν < μ :=
  TauCeti.PartitionLex.partition_lt_iff.mpr <|
    lex_lt_of_dominates_of_ne (strictlyDominates_iff.mp h).1 (strictlyDominates_iff.mp h).2

/-- Dominance refines the lexicographic linear order on partitions. -/
theorem lex_le_of_dominates {n : ℕ} {μ ν : n.Partition} (h : μ.Dominates ν) : ν ≤ μ := by
  rcases eq_or_ne μ ν with rfl | hne
  · exact le_rfl
  · exact TauCeti.PartitionLex.partition_le_iff.mpr (lex_lt_of_dominates_of_ne h hne).le

/-- The one-part partition dominates every partition of the same natural number. -/
@[simp]
theorem indiscrete_dominates {n : ℕ} (μ : n.Partition) : (indiscrete n).Dominates μ := by
  rintro (_ | k)
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa [indiscrete_parts hn] using
      ((List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq (sum_sort_parts μ)

/-- A partition dominates the one-part partition only when it is that partition. -/
@[simp]
theorem dominates_indiscrete_iff {n : ℕ} {μ : n.Partition} :
    μ.Dominates (indiscrete n) ↔ μ = indiscrete n :=
  ⟨fun h => h.antisymm (indiscrete_dominates μ), by rintro rfl; exact dominates_refl _⟩

/-- The partition `(n - 1, 1)` dominates exactly the partitions other than `(n)`.
Thus it is the unique coatom of the dominance order for `n ≥ 2`. -/
theorem dominates_iff_ne_indiscrete_of_parts_eq_pair {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts = {n - 1, 1}) : μ.Dominates ν ↔ ν ≠ indiscrete n := by
  have hn : 2 ≤ n := by
    have := μ.parts_pos (show n - 1 ∈ μ.parts by simp [hμ])
    omega
  have hsort : μ.parts.sort (· ≥ ·) = [n - 1, 1] := by
    rw [hμ, Multiset.insert_eq_cons,
      Multiset.sort_cons _ _ _ (by simp; omega), Multiset.sort_singleton]
  have hne : μ ≠ indiscrete n := by
    intro h
    have hcard := congrArg Multiset.card (hμ.symm.trans (congrArg parts h))
    simp [indiscrete_parts (by omega : n ≠ 0)] at hcard
  constructor
  · intro h hν
    exact hne (dominates_indiscrete_iff.mp (hν ▸ h))
  · intro hν
    rw [dominates_iff]
    intro k
    have hsum := sum_sort_parts ν
    have hle := (List.take_sublist k (ν.parts.sort (· ≥ ·))).sum_le_sum
      (fun _ _ => Nat.zero_le _)
    rw [hsort]
    rcases k with _ | k
    · simp
    rcases k with _ | k
    · cases hs : ν.parts.sort (· ≥ ·) with
      | nil => simp [hs] at hsum; omega
      | cons a l =>
        cases l with
        | nil =>
          have ha : a = n := by simpa [hs] using hsum
          apply (hν (sort_parts_injective (by
            simp [hs, ha, indiscrete_parts (by omega : n ≠ 0)]))).elim
        | cons b l =>
          have hbmem : b ∈ ν.parts.sort (· ≥ ·) := by rw [hs]; simp
          have hb : 0 < b := ν.parts_pos ((Multiset.mem_sort _).mp hbmem)
          simp only [hs, List.sum_cons] at hsum
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
          omega
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hle.trans_eq hsum

/-! ### Adding a part `1` -/

/-- The partition of `n + 1` obtained from a partition `ν` of `n` by adding a part `1`, that is,
a new row of length one at the bottom of its Young diagram. -/
def addOne {n : ℕ} (ν : n.Partition) : (n + 1).Partition where
  parts := 1 ::ₘ ν.parts
  parts_pos hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact Nat.one_pos
    · exact ν.parts_pos hi
  parts_sum := by rw [Multiset.sum_cons, ν.parts_sum, add_comm]

/-- The parts of `addOne ν` are those of `ν` with a part `1` added. -/
@[simp]
theorem addOne_parts {n : ℕ} (ν : n.Partition) : (addOne ν).parts = 1 ::ₘ ν.parts :=
  (rfl)

/-- The sorted parts of `ν` with a part `1` added are those of `ν` followed by `1`. -/
theorem sort_parts_addOne {n : ℕ} (ν : n.Partition) :
    (addOne ν).parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) ++ [1] := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab)
    (Multiset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    exact ν.parts_pos ((Multiset.mem_sort _).mp ha)
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.coe_singleton, addOne_parts, ← Multiset.singleton_add, add_comm]

/-- The lexicographic step: if the sorted parts of `ν` exceed `B ++ [b]` (with a part `0` dropped),
then appending a part `1` to `ν` exceeds `B ++ [b + 1]`. -/
private theorem append_lt_append_one {B N : List ℕ} {b : ℕ} (hN : ∀ x ∈ N, 0 < x)
    (hsum : N.sum = B.sum + b) (hlt : B ++ (if b = 0 then [] else [b]) < N) :
    B ++ [b + 1] < N ++ [1] := by
  induction B generalizing N with
  | nil =>
    exfalso
    rcases N with _ | ⟨y, N₀⟩
    · split_ifs at hlt <;> simp at hlt
    · have hy := hN y List.mem_cons_self
      have hN₀ : 0 < N₀.sum ∨ N₀ = [] := by
        rcases N₀ with _ | ⟨z, N₁⟩
        · exact Or.inr rfl
        · exact Or.inl (lt_of_lt_of_le (hN z (by simp)) (by simp))
      simp only [List.sum_cons, List.sum_nil, zero_add] at hsum
      split_ifs at hlt with hb
      · omega
      · rw [List.nil_append, List.cons_lt_cons_iff] at hlt
        rcases hlt with hlt | ⟨rfl, hlt⟩
        · omega
        · rcases hN₀ with hN₀ | rfl
          · omega
          · simp at hlt
  | cons x B ih =>
    rcases N with _ | ⟨y, N₀⟩
    · simp at hlt
    · rw [List.cons_append, List.cons_lt_cons_iff] at hlt
      rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨rfl, ih (fun z hz ↦ hN z (List.mem_cons_of_mem _ hz)) ?_ hlt⟩
        simp only [List.sum_cons] at hsum
        omega

/-- **Adding a box to the last row is monotone for the lexicographic order.** Let `p` arise from
`p'` by adding a box at the end of the last row (or a new row of length one), so that the sorted
parts of `p` and `p'` are `B ++ [b + 1]` and `B ++ [b]` (with a part `0` dropped). Then every
partition `ν` lexicographically larger than `p'` gives a partition `addOne ν` lexicographically
larger than `p`. -/
theorem lex_lt_addOne {n : ℕ} {p : (n + 1).Partition} {p' : n.Partition} {B : List ℕ} {b : ℕ}
    (hp : p.parts.sort (· ≥ ·) = B ++ [b + 1])
    (hp' : p'.parts.sort (· ≥ ·) = B ++ if b = 0 then [] else [b]) {ν : n.Partition}
    (hν : p' < ν) : p < addOne ν := by
  have hsum : (ν.parts.sort (· ≥ ·)).sum = B.sum + b := by
    have h := sum_sort_parts p'
    rw [hp'] at h
    rw [sum_sort_parts ν, ← h]
    split_ifs <;> simp_all
  rw [TauCeti.PartitionLex.partition_lt_iff] at hν ⊢
  rw [hp'] at hν
  rw [hp, sort_parts_addOne]
  exact append_lt_append_one (fun x hx ↦ ν.parts_pos ((Multiset.mem_sort _).mp hx)) hsum hν

end Nat.Partition
