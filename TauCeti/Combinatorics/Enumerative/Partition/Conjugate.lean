/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Sum.Min
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Conjugate partitions and dominance

Mathlib defines the conjugate `Nat.Partition.conjugate` of a natural-number partition by
transposing its Young diagram, and proves that conjugation is an involution
(`Nat.Partition.conjugate_conjugate`).  This file records the parts and the Young diagram of the
conjugate, and proves that conjugation reverses the dominance order. The parts of the conjugate
are the column lengths of the original partition, so conjugation exchanges the number of parts with
the largest part (`Nat.Partition.card_conjugate_parts`, `Nat.Partition.sup_conjugate_parts`); in
particular conjugation restricts to explicit equivalences between partitions with bounded or exact
number of parts and those with bounded or exact largest part (`Nat.Partition.conjugateBoundedEquiv`,
`Nat.Partition.conjugateExactEquiv`), so as many partitions of `n` have `j` parts as have largest
part `j` (`Nat.Partition.card_filter_card_parts_eq_card_filter_sup_eq`). The multiplicities of the
parts of `μ` and its conjugate are the consecutive differences of column and row lengths
(`Nat.Partition.count_conjugate_parts`, `Nat.Partition.count_parts_eq_sub_colLen`), and
`Nat.Partition.sum_map_conjugate_parts` turns a sum over them into a sum over columns, where
column `k` counts the parts larger than `k`. Dually, row `i` of the Young diagram of `μ` has one
cell for each part of the conjugate larger than `i`
(`Nat.Partition.card_filter_lt_rowLen_conjugate`).
Consequently dominance can be read off column by column: `μ` dominates `ν` exactly when, for every
`k`, the first `k` columns of the Young diagram of `μ` hold at most as many boxes as those of `ν`
(`Nat.Partition.dominates_iff_forall_sum_map_min_le`). Comparing the first columns, a partition
has at most as many parts as each partition it dominates (`Nat.Partition.Dominates.card_parts_le`).
For partitions given by finite families of parts the column counts are `∑ j, min k (μ j)`
(`Nat.Partition.ofSums_dominates_ofSums_iff`).
Since the `k` largest parts of the conjugate of `μ` sum to `∑ᵢ min k μᵢ`
(`Nat.Partition.sum_take_sort_conjugate_parts`), the conjugate of `μ` dominates `ν` exactly when
the `k` largest parts of `ν` sum to at most `∑ᵢ min k μᵢ` for every `k`
(`Nat.Partition.conjugate_dominates_iff`), the condition of the Gale–Ryser theorem.
Counting columns also identifies the conjugates of the two extreme shapes
(`TauCeti.Nat.Partition.conjugate_ones`, `TauCeti.Nat.Partition.conjugate_indiscrete`) and of the
shape `(n + 1, 1)` as `(2, 1ⁿ)` (`TauCeti.Nat.Partition.conjugate_parts_singletonSecondRow`,
`Nat.Partition.conjugate_parts_eq_cons_two_replicate_one_iff`).
By the first of these, `(1ⁿ)` is the least partition of `n` in dominance order: every partition of
`n` dominates it (`Nat.Partition.dominates_ones`), and it dominates only itself
(`TauCeti.Nat.Partition.ones_dominates_iff`).

The reversal theorem supplies the order duality behind the row/column symmetry of Specht
modules and permutation modules.

The Young diagrams of the two extreme partitions, which the duality exchanges, are recorded
with the partition–diagram correspondence in `TauCeti/Combinatorics/Young/Partitions.lean`
(`YoungDiagram.rowLen_ofPartition_ones_le_one` and
`YoungDiagram.colLen_ofPartition_indiscrete_le_one`).

## References

* W. Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, §1.1.
* [Mathlib PR #42725](https://github.com/leanprover-community/mathlib4/pull/42725)
  (Kim Morrison) — the draft upstream adaptation of the dominance material; the dot-notation
  `Dominates.conjugate` and the name and orientation of `conjugate_dominates_conjugate_iff`
  follow the form prepared for that PR.
-/

public section

namespace TauCeti

open scoped BigOperators

private theorem sum_map_min_rowLens_eq_card_filter_snd (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.map (min k)).sum = (μ.cells.filter fun c => c.2 < k).card := by
  rw [YoungDiagram.rowLens, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  symm
  calc
    (μ.cells.filter fun c => c.2 < k).card =
        ∑ i ∈ Finset.range (μ.colLen 0),
          ((μ.cells.filter fun c => c.2 < k).filter fun c => c.1 = i).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
      exact μ.up_left_mem (by rfl) c.2.zero_le hc.1
    _ = ∑ i ∈ Finset.range (μ.colLen 0), min k (μ.rowLen i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hfiber :
          (μ.cells.filter fun c => c.2 < k).filter (fun c => c.1 = i) =
            {i} ×ˢ Finset.range (min k (μ.rowLen i)) := by
        ext c
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_range, lt_min_iff]
        rw [YoungDiagram.mem_iff_lt_rowLen]
        aesop
      rw [hfiber, Finset.card_product]
      simp

private theorem card_filter_fst_transpose (μ : YoungDiagram) (k : ℕ) :
    (μ.transpose.cells.filter fun c => c.1 < k).card = (μ.cells.filter fun c => c.2 < k).card := by
  apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
  intro c
  simp

private theorem sum_take_transpose_rowLens (μ : YoungDiagram) (k : ℕ) :
    (μ.transpose.rowLens.take k).sum = (μ.rowLens.map (min k)).sum := by
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst, card_filter_fst_transpose,
    sum_map_min_rowLens_eq_card_filter_snd]

private theorem sum_sub_add_mul_length_takeWhile {l : List ℕ} (hl : l.SortedGE) (k : ℕ) :
    (l.map fun x => x - k).sum +
        k * (l.takeWhile fun x => decide (k < x)).length =
      (l.takeWhile fun x => decide (k < x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hlsorted : l.SortedGE := hl.pairwise.tail.sortedGE
      by_cases ha : k < a
      · rw [List.takeWhile_cons_of_pos (by simpa using ha)]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have htail := ih hlsorted
        rw [Nat.mul_succ]
        omega
      · have hale : a ≤ k := Nat.le_of_not_gt ha
        have htail : ∀ x ∈ l, x ≤ k := by
          intro x hx
          exact (hl.pairwise.rel_head_tail (by simpa using hx)).trans hale
        have hsum : (l.map fun x => x - k).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact Nat.sub_eq_zero_of_le (htail x hx)
        rw [List.takeWhile_cons_of_neg (by simpa using ha)]
        simp only [List.map_cons, List.sum_cons, List.sum_nil, List.length_nil, mul_zero,
          add_zero, Nat.sub_eq_zero_of_le hale]
        simpa only [zero_add] using hsum

private theorem sum_take_le_mul_add_sum_sub (l : List ℕ) (k r : ℕ) :
    (l.take r).sum ≤ k * r + (l.map fun x => x - k).sum := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
      cases l with
      | nil => simp
      | cons a l =>
          simp only [List.take_succ_cons, List.sum_cons, List.map_cons, Nat.mul_succ]
          have htail := ih l
          omega

private theorem sum_min_add_sum_sub (l : List ℕ) (k : ℕ) :
    (l.map (min k)).sum + (l.map fun x => x - k).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      omega

private theorem sum_map_min_le_of_prefix_sum_le {l₁ l₂ : List ℕ}
    (hl₂ : l₂.SortedGE) (hsum : l₁.sum = l₂.sum)
    (hle : ∀ r, (l₂.take r).sum ≤ (l₁.take r).sum) (k : ℕ) :
    (l₁.map (min k)).sum ≤ (l₂.map (min k)).sum := by
  let r := (l₂.takeWhile fun x => decide (k < x)).length
  have htake :
      l₂.take r = l₂.takeWhile fun x => decide (k < x) := by
    dsimp only [r]
    calc
      l₂.take (l₂.takeWhile fun x => decide (k < x)).length =
          ((l₂.takeWhile fun x => decide (k < x)) ++
            l₂.dropWhile fun x => decide (k < x)).take
              (l₂.takeWhile fun x => decide (k < x)).length := by
        rw [l₂.takeWhile_append_dropWhile]
      _ = l₂.takeWhile fun x => decide (k < x) := List.take_left
  have hexcess :
      (l₂.map fun x => x - k).sum + k * r = (l₂.take r).sum := by
    rw [htake]
    exact sum_sub_add_mul_length_takeWhile hl₂ k
  have hsub :
      (l₂.map fun x => x - k).sum ≤ (l₁.map fun x => x - k).sum := by
    have hpref := hle r
    have hupper := sum_take_le_mul_add_sum_sub l₁ k r
    omega
  have hsplit₁ := sum_min_add_sum_sub l₁ k
  have hsplit₂ := sum_min_add_sum_sub l₂ k
  omega

end TauCeti

/-- The Young diagram of the conjugate partition is the transposed Young diagram. -/
@[simp]
theorem YoungDiagram.ofPartition_conjugate {n : ℕ} (μ : n.Partition) :
    YoungDiagram.ofPartition μ.conjugate = (YoungDiagram.ofPartition μ).transpose := by
  rw [Nat.Partition.conjugate]
  exact YoungDiagram.ofPartition_toPartition _

namespace Nat.Partition

/-- A partition is self-conjugate exactly when its Young diagram is symmetric. -/
theorem conjugate_eq_self_iff {n : ℕ} {μ : n.Partition} :
    μ.conjugate = μ ↔ (YoungDiagram.ofPartition μ).transpose = YoungDiagram.ofPartition μ := by
  rw [← YoungDiagram.ofPartition_conjugate]
  exact YoungDiagram.ofPartition_injective.eq_iff.symm

/-- The parts of the conjugate partition are the row lengths of the transposed diagram. -/
@[simp]
theorem conjugate_parts {n : ℕ} (μ : n.Partition) :
    μ.conjugate.parts = ((YoungDiagram.ofPartition μ).transpose.rowLens : Multiset ℕ) := by
  rw [Nat.Partition.conjugate]
  exact YoungDiagram.toPartition_parts _ _

-- Not `@[simp]`: with `conjugate_parts` in the default simp set the left-hand side is no
-- longer in simp normal form (the parts reduce to the transposed row lengths before sorting).
/-- The decreasing parts of the conjugate partition are the row lengths of the transposed
diagram. -/
theorem conjugate_parts_sort {n : ℕ} (μ : n.Partition) :
    μ.conjugate.parts.sort (· ≥ ·) = (YoungDiagram.ofPartition μ).transpose.rowLens := by
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts μ.conjugate,
    YoungDiagram.ofPartition_conjugate]

-- Not `@[simp]`, here and in `sup_conjugate_parts`: `conjugate_parts` rewrites the left-hand side
-- first.
/-- **The conjugate partition has as many parts as the largest part of the original**: its parts
are the columns of the Young diagram, and there are as many columns as cells in the first row. -/
theorem card_conjugate_parts {n : ℕ} (μ : n.Partition) :
    Multiset.card μ.conjugate.parts = μ.parts.sup := by
  rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose, YoungDiagram.rowLen_zero_ofPartition]

open Finset in
/-- Row `i` of the Young diagram of `μ` has one cell for each row of the diagram of the conjugate
of `μ` longer than `i`. -/
theorem card_filter_lt_rowLen_conjugate {n : ℕ} (μ : n.Partition) (i : ℕ) :
    #{j : Fin μ.conjugate.parts.card | i < (YoungDiagram.ofPartition μ.conjugate).rowLen j} =
      (YoungDiagram.ofPartition μ).rowLen i := by
  simp only [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, Fin.card_filter_val_lt,
    min_eq_right_iff, card_conjugate_parts, ← YoungDiagram.rowLen_zero_ofPartition]
  exact YoungDiagram.rowLen_anti _ _ _ (Nat.zero_le _)

/-- **The largest part of the conjugate partition is the number of parts of the original**: it is
the length of the first column of the Young diagram. -/
theorem sup_conjugate_parts {n : ℕ} (μ : n.Partition) :
    μ.conjugate.parts.sup = Multiset.card μ.parts := by
  rw [← YoungDiagram.rowLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition]

/-- The multiplicity of `i + 1` in the conjugate partition is `λ_i - λ_{i + 1}`, the number of
columns of length `i + 1` of the Young diagram of `μ`. -/
theorem count_conjugate_parts {n : ℕ} (μ : n.Partition) (i : ℕ) :
    μ.conjugate.parts.count (i + 1) =
      (YoungDiagram.ofPartition μ).rowLen i - (YoungDiagram.ofPartition μ).rowLen (i + 1) := by
  rw [Multiset.count_eq_card_filter_eq, conjugate_parts, YoungDiagram.card_filter_coe_rowLens,
    YoungDiagram.colLen_transpose]
  simp only [YoungDiagram.rowLen_transpose, eq_comm (a := i + 1)]
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range, ← Finset.card_filter,
    YoungDiagram.card_filter_colLen_eq_rowLen_sub]

/-- Dual multiplicity identity: the multiplicity of `i + 1` in `μ` is `λ'_i - λ'_{i + 1}`. -/
theorem count_parts_eq_sub_colLen {n : ℕ} (μ : n.Partition) (i : ℕ) :
    μ.parts.count (i + 1) =
      (YoungDiagram.ofPartition μ).colLen i - (YoungDiagram.ofPartition μ).colLen (i + 1) := by
  simpa using count_conjugate_parts μ.conjugate i

/-- Conjugation restricts to an equivalence between partitions of `n` with at most `k` parts and
partitions of `n` whose every part is at most `k`. -/
def conjugateBoundedEquiv (n k : ℕ) :
    {μ : n.Partition // μ.parts.card ≤ k} ≃ {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ k} where
  toFun μ := ⟨μ.val.conjugate,
    Multiset.sup_le.mp ((sup_conjugate_parts μ.val).trans_le μ.property)⟩
  invFun μ := ⟨μ.val.conjugate,
    (card_conjugate_parts μ.val).trans_le (Multiset.sup_le.mpr μ.property)⟩
  left_inv μ := Subtype.ext (conjugate_conjugate μ.val)
  right_inv μ := Subtype.ext (conjugate_conjugate μ.val)

/-- The forward map of `Nat.Partition.conjugateBoundedEquiv` is conjugation. -/
@[simp]
theorem coe_conjugateBoundedEquiv_apply {n k : ℕ}
    (μ : {μ : n.Partition // μ.parts.card ≤ k}) :
    (conjugateBoundedEquiv n k μ : n.Partition) = μ.val.conjugate :=
  (rfl)

/-- The inverse of `Nat.Partition.conjugateBoundedEquiv` is conjugation. -/
@[simp]
theorem coe_conjugateBoundedEquiv_symm_apply {n k : ℕ}
    (μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ k}) :
    ((conjugateBoundedEquiv n k).symm μ : n.Partition) = μ.val.conjugate :=
  (rfl)

/-- Conjugation restricts to an equivalence between partitions of `n` with exactly `k` parts and
partitions of `n` whose largest part is `k`. -/
def conjugateExactEquiv (n k : ℕ) :
    {μ : n.Partition // μ.parts.card = k} ≃ {μ : n.Partition // μ.parts.sup = k} where
  toFun μ := ⟨μ.val.conjugate, (sup_conjugate_parts μ.val).trans μ.property⟩
  invFun μ := ⟨μ.val.conjugate, (card_conjugate_parts μ.val).trans μ.property⟩
  left_inv μ := Subtype.ext (conjugate_conjugate μ.val)
  right_inv μ := Subtype.ext (conjugate_conjugate μ.val)

/-- The forward map of `Nat.Partition.conjugateExactEquiv` is conjugation. -/
@[simp]
theorem coe_conjugateExactEquiv_apply {n k : ℕ} (μ : {μ : n.Partition // μ.parts.card = k}) :
    (conjugateExactEquiv n k μ : n.Partition) = μ.val.conjugate :=
  (rfl)

/-- The inverse of `Nat.Partition.conjugateExactEquiv` is conjugation. -/
@[simp]
theorem coe_conjugateExactEquiv_symm_apply {n k : ℕ}
    (μ : {μ : n.Partition // μ.parts.sup = k}) :
    ((conjugateExactEquiv n k).symm μ : n.Partition) = μ.val.conjugate :=
  (rfl)

open Finset in
/-- **Conjugation exchanges the number of parts with the largest part**: as many partitions of `n`
have exactly `j` parts as have largest part `j`. -/
theorem card_filter_card_parts_eq_card_filter_sup_eq (n j : ℕ) :
    #{ν : n.Partition | Multiset.card ν.parts = j} = #{ν : n.Partition | ν.parts.sup = j} := by
  simpa only [← Fintype.card_subtype] using Fintype.card_congr (conjugateExactEquiv n j)

/-- **The parts of the conjugate partition are the column lengths.** A sum over the parts of the
conjugate of `μ` is the sum over columns `k`, where column `k` has one cell for each part of `μ`
larger than `k`. The range of columns may be any bound on the parts of `μ`; the empty columns
beyond the largest part contribute `g 0 = 0`. -/
theorem sum_map_conjugate_parts {M : Type*} [AddCommMonoid M] {n : ℕ} (μ : n.Partition)
    (g : ℕ → M) (hg : g 0 = 0) {m : ℕ} (hm : ∀ i ∈ μ.parts, i ≤ m) :
    (μ.conjugate.parts.map g).sum =
      ∑ k ∈ Finset.range m, g (μ.parts.filter (k < ·)).card := by
  set D := YoungDiagram.ofPartition μ
  -- A column beyond the bound `m` is empty, so the first row has length at most `m`.
  have hcol (k : ℕ) : (0 < D.colLen k) ↔ k < D.rowLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  have hrow : D.rowLen 0 ≤ m := by
    by_contra! h
    have hpos := (hcol m).mpr h
    rw [YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem] at hpos
    obtain ⟨i, hi⟩ := hpos
    rw [Multiset.mem_filter] at hi
    exact (hm i hi.1).not_gt hi.2
  rw [conjugate_parts, YoungDiagram.sum_map_coe_rowLens, YoungDiagram.colLen_transpose]
  simp only [YoungDiagram.rowLen_transpose, ← YoungDiagram.colLen_ofPartition]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hrow) fun k _ hk => ?_
  rw [Finset.mem_range, ← hcol, not_lt, Nat.le_zero] at hk
  rw [hk, hg]

/-- **Conjugation of partitions reverses dominance.** If `μ` dominates `ν`, then the conjugate
of `ν` dominates the conjugate of `μ`. -/
protected theorem Dominates.conjugate {n : ℕ} {μ ν : n.Partition} (h : μ.Dominates ν) :
    ν.conjugate.Dominates μ.conjugate := by
  rw [dominates_iff]
  intro k
  rw [conjugate_parts_sort, conjugate_parts_sort,
    TauCeti.sum_take_transpose_rowLens, TauCeti.sum_take_transpose_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  apply TauCeti.sum_map_min_le_of_prefix_sum_le
  · exact (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
  · rw [sum_sort_parts, sum_sort_parts]
  · exact dominates_iff.mp h

/-- Conjugation of partitions reverses dominance: the conjugate of `μ` dominates the conjugate
of `ν` exactly when `ν` dominates `μ`. -/
@[simp]
theorem conjugate_dominates_conjugate_iff {n : ℕ} {μ ν : n.Partition} :
    μ.conjugate.Dominates ν.conjugate ↔ ν.Dominates μ :=
  ⟨fun h => by simpa using h.conjugate, fun h => h.conjugate⟩

/-- **Conjugation of partitions reverses strict dominance.** If `μ` strictly dominates `ν`, then the
conjugate of `ν` strictly dominates the conjugate of `μ`. -/
protected theorem StrictlyDominates.conjugate {n : ℕ} {μ ν : n.Partition}
    (h : μ.StrictlyDominates ν) : ν.conjugate.StrictlyDominates μ.conjugate := by
  rw [strictlyDominates_iff] at h ⊢
  exact ⟨h.1.conjugate, fun heq => h.2 (by simpa using congrArg conjugate heq.symm)⟩

/-- The `k` largest parts of the conjugate of `μ` sum to `∑ᵢ min k μᵢ`: both sides count the boxes
in the first `k` columns of the Young diagram of `μ`. -/
theorem sum_take_sort_conjugate_parts {n : ℕ} (μ : n.Partition) (k : ℕ) :
    ((μ.conjugate.parts.sort (· ≥ ·)).take k).sum = (μ.parts.map (min k)).sum := by
  rw [conjugate_parts_sort, TauCeti.sum_take_transpose_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.sort_eq]

/-- **The Gale–Ryser condition.** The conjugate of `μ` dominates `ν` exactly when, for every `k`,
the `k` largest parts of `ν` sum to at most `∑ᵢ min k μᵢ`, the number of boxes in the first `k`
columns of the Young diagram of `μ`. -/
theorem conjugate_dominates_iff {n : ℕ} {μ ν : n.Partition} :
    μ.conjugate.Dominates ν ↔
      ∀ k, ((ν.parts.sort (· ≥ ·)).take k).sum ≤ (μ.parts.map (min k)).sum := by
  simp only [dominates_iff, sum_take_sort_conjugate_parts]

/-- Dominance compared column by column: `μ` dominates `ν` exactly when, for every `k`, the first
`k` columns of the Young diagram of `μ` hold at most as many boxes as those of `ν`. These boxes
number `∑ᵢ min k λᵢ` over the parts `λᵢ`. For the Jordan type of a nilpotent endomorphism this
sum is the dimension of the kernel of its `k`-th power. -/
theorem dominates_iff_forall_sum_map_min_le {n : ℕ} {μ ν : n.Partition} :
    μ.Dominates ν ↔ ∀ k, (μ.parts.map (min k)).sum ≤ (ν.parts.map (min k)).sum := by
  rw [← conjugate_dominates_conjugate_iff, conjugate_dominates_iff]
  simp only [sum_take_sort_conjugate_parts]

/-- **A partition has at most as many parts as each partition it dominates**: compare the first
columns of the Young diagrams, which have one box for each part. -/
theorem Dominates.card_parts_le {n : ℕ} {μ ν : n.Partition} (h : μ.Dominates ν) :
    Multiset.card μ.parts ≤ Multiset.card ν.parts := by
  simpa only [sum_map_min_one] using dominates_iff_forall_sum_map_min_le.1 h 1

/-- Dominance of partitions given by finite families of parts, compared column by column. For
families `μ` and `ν` of natural numbers with the same total `n`, the partition of `n` whose parts
are the nonzero `μ j` dominates the one whose parts are the nonzero `ν l` exactly when
`∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for every `k`. -/
theorem ofSums_dominates_ofSums_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} {μ : ι → ℕ}
    {ν : κ → ℕ} (hμ : ∑ j, μ j = n) (hν : ∑ l, ν l = n) :
    (ofSums n _ ((Finset.sum_eq_multiset_sum _ μ).symm.trans hμ)).Dominates
        (ofSums n _ ((Finset.sum_eq_multiset_sum _ ν).symm.trans hν)) ↔
      ∀ k, ∑ j, min k (μ j) ≤ ∑ l, min k (ν l) := by
  rw [dominates_iff_forall_sum_map_min_le]
  refine forall_congr' fun k ↦ ?_
  rw [ofSums_parts, ofSums_parts, Finset.sum_map_min_filter_ne_zero,
    Finset.sum_map_min_filter_ne_zero]

end Nat.Partition

namespace TauCeti.Nat.Partition

/-- The conjugate of `(1ⁿ)` is the one-row partition `(n)`. -/
@[simp]
theorem conjugate_ones (n : ℕ) : (ones n).conjugate = _root_.Nat.Partition.indiscrete n :=
  (_root_.Nat.Partition.card_parts_le_one_iff _).mp <| by
    rw [_root_.Nat.Partition.card_conjugate_parts, ones_parts, Multiset.sup_le]
    exact fun _ hb => (Multiset.eq_of_mem_replicate hb).le

/-- The conjugate of the one-row partition `(n)` is `(1ⁿ)`. -/
@[simp]
theorem conjugate_indiscrete (n : ℕ) : (_root_.Nat.Partition.indiscrete n).conjugate = ones n := by
  rw [← conjugate_ones, _root_.Nat.Partition.conjugate_conjugate]

/-- **The partition `(1ⁿ)` is the least in dominance order**: every partition of `n` dominates
it. -/
@[simp]
theorem _root_.Nat.Partition.dominates_ones {n : ℕ} (μ : n.Partition) : μ.Dominates (ones n) := by
  rw [← _root_.Nat.Partition.conjugate_dominates_conjugate_iff, conjugate_ones]
  exact _root_.Nat.Partition.indiscrete_dominates _

/-- The partition `(1ⁿ)` dominates only itself. -/
@[simp]
theorem ones_dominates_iff {n : ℕ} {μ : n.Partition} : (ones n).Dominates μ ↔ μ = ones n :=
  ⟨fun h => μ.dominates_ones.antisymm h, by rintro rfl; exact _root_.Nat.Partition.dominates_refl _⟩

/-- **The conjugate of the shape `(n + 1, 1)` is `(2, 1ⁿ)`**: the first column of `(n + 1, 1)` has
two cells and each of the next `n` columns has one. -/
theorem conjugate_parts_singletonSecondRow (n : ℕ) :
    (singletonSecondRow n).conjugate.parts = 2 ::ₘ Multiset.replicate n 1 := by
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · rw [(singletonSecondRow n).conjugate.count_parts_zero]
    simp [Multiset.count_replicate]
  -- Count the multiplicity of `j` as the sum of its indicator, the form of a column count.
  have hcount (s : Multiset ℕ) : s.count j = (s.map fun x ↦ if x = j then 1 else 0).sum := by
    rw [Multiset.sum_map_eq_nsmul_single j fun _ h _ ↦ by simp [h]]
    simp
  rw [hcount, hcount, (singletonSecondRow n).sum_map_conjugate_parts _ (by simp [hj.symm])
    (m := n + 1) (by simp), Finset.sum_range_succ']
  have hk (k : ℕ) (hk : k ∈ Finset.range n) :
      ((singletonSecondRow n).parts.filter (k + 1 < ·)).card = 1 := by
    simp [Finset.mem_range.mp hk]
  rw [Finset.sum_congr rfl fun k hk' ↦ by rw [hk k hk']]
  simp [Multiset.filter_singleton, add_comm]

/-- The shape `(2, 1)` of `3` is its own conjugate. -/
@[simp]
theorem conjugate_singletonSecondRow_one :
    (singletonSecondRow 1).conjugate = singletonSecondRow 1 := by
  ext1
  rw [conjugate_parts_singletonSecondRow, singletonSecondRow_parts]
  rfl

/-- A partition of `n` has conjugate `(2, 1ⁿ⁻²)` if and only if its parts are `{n - 1, 1}`. Both
sides are false for `n < 2`. -/
theorem _root_.Nat.Partition.conjugate_parts_eq_cons_two_replicate_one_iff {n : ℕ}
    (μ : n.Partition) :
    μ.conjugate.parts = 2 ::ₘ Multiset.replicate (n - 2) 1 ↔ μ.parts = {n - 1, 1} := by
  match n with
  | 0 => simp [_root_.Nat.Partition.partition_zero_parts]
  | 1 => simp [_root_.Nat.Partition.partition_one_parts]
  | m + 2 =>
    have h : μ.conjugate = (singletonSecondRow m).conjugate ↔ μ = singletonSecondRow m :=
      (Function.Involutive.injective _root_.Nat.Partition.conjugate_conjugate).eq_iff
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one, _root_.Nat.Partition.ext_iff,
      conjugate_parts_singletonSecondRow, singletonSecondRow_parts] using h

end TauCeti.Nat.Partition
