/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity

import Mathlib.Data.Nat.Choose.Sum

/-!
# Rows, columns, multiplicities, and Stanley's row-index sum `n(λ)`

This file relates the three readings of an integer partition — row lengths `λᵢ`, column lengths
`λ'ⱼ`, and part multiplicities `mᵢ(λ)` — and proves Stanley's Proposition 1.8.3 for the row-index
sum `n(λ) = ∑_{(i, j) ∈ λ} i`:

* **Multiplicities of the conjugate**: the number of columns of length `i + 1` of a Young diagram
  `μ` is `μ.rowLen i - μ.rowLen (i + 1)` (`YoungDiagram.card_colLen_eq_succ`), hence
  `μ.conjugate.parts.count (i + 1) = rowLen i - rowLen (i + 1)`
  (`Nat.Partition.count_conjugate_parts`) and dually
  `μ.parts.count (i + 1) = colLen i - colLen (i + 1)` (`Nat.Partition.count_parts_eq_sub_colLen`).
* **Conjugation equivalences**: conjugation restricts to equivalences between partitions of `n`
  with at most `k` parts and partitions with every part at most `k`
  (`Nat.Partition.conjugateBoundedEquiv`), and between partitions with exactly `k` parts and
  partitions with largest part `k` (`Nat.Partition.conjugateExactEquiv`).
* **Multiplicity-vector size and length**: for `s : ℕ →₀ ℕ`, the partition
  `TauCeti.sigmaPartitionEquivFinsupp.symm s` has size `s.sum (fun r k ↦ (r + 1) * k)` and
  `s.sum (fun _ k ↦ k)` parts.
* **Stanley's Proposition 1.8.3**: `YoungDiagram.rowIndexSum μ = ∑ c ∈ μ.cells, c.1` satisfies
  `μ.rowIndexSum = ∑ i ∈ range (μ.colLen 0), i * μ.rowLen i`,
  `μ.rowIndexSum = ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2`, and
  `∑ j ∈ range (μ.rowLen 0), μ.colLen j ^ 2 = μ.card + 2 * μ.rowIndexSum`.

## Main definitions

* `Nat.Partition.conjugateBoundedEquiv`: equivalence `{μ : n.Partition // μ.parts.card ≤ k} ≃
  {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ k}`.
* `Nat.Partition.conjugateExactEquiv`: equivalence `{μ : n.Partition // μ.parts.card = k} ≃
  {μ : n.Partition // μ.parts.sup = k}`.
* `YoungDiagram.rowIndexSum`: Stanley's `n(λ) = ∑ c ∈ μ.cells, c.1`.

## Main results

* `YoungDiagram.card_colLen_eq_succ`, `Nat.Partition.count_conjugate_parts`,
  `Nat.Partition.count_parts_eq_sub_colLen`: part multiplicities as row/column differences.
* `TauCeti.fst_sigmaPartitionEquivFinsupp_symm_eq_sum`,
  `TauCeti.card_parts_sigmaPartitionEquivFinsupp_symm`: size and length from multiplicity vectors.
* `YoungDiagram.rowIndexSum_eq_sum_rowLen`, `YoungDiagram.rowIndexSum_eq_sum_choose`,
  `YoungDiagram.sum_sq_colLen`: Stanley's Proposition 1.8.3 and column-squares identity.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 1.8, Proposition 1.8.3, p. 69.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Oxford University
  Press, 1995, Chapter I, Section 1, (1.5)–(1.6).
-/

public section

open Finset

namespace YoungDiagram

/-- Column `j` of a Young diagram `μ` has length `i + 1` for exactly
`μ.rowLen i - μ.rowLen (i + 1)` columns. -/
theorem card_colLen_eq_succ (μ : YoungDiagram) (i : ℕ) :
    #{j ∈ range (μ.rowLen 0) | μ.colLen j = i + 1} = μ.rowLen i - μ.rowLen (i + 1) := by
  have hset : (range (μ.rowLen 0)).filter (fun j ↦ μ.colLen j = i + 1) =
      Ico (μ.rowLen (i + 1)) (μ.rowLen i) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    have hle0 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
    have h1 : i < μ.colLen j ↔ j < μ.rowLen i := by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    have h2 : i + 1 < μ.colLen j ↔ j < μ.rowLen (i + 1) := by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    constructor
    · rintro ⟨_, hcol⟩
      exact ⟨not_lt.1 (mt h2.2 (by omega)), h1.1 (by omega)⟩
    · rintro ⟨hge, hlt⟩
      refine ⟨lt_of_lt_of_le hlt hle0, ?_⟩
      have ha : i < μ.colLen j := h1.2 hlt
      have hb : ¬i + 1 < μ.colLen j := mt h2.1 (not_lt.2 hge)
      omega
  rw [hset, Nat.card_Ico]

/-- Stanley's `n(λ)`: the sum of the `0`-indexed row coordinates of the cells of `μ`. -/
def rowIndexSum (μ : YoungDiagram) : ℕ :=
  ∑ c ∈ μ.cells, c.1

/-- `n(λ) = ∑_{i < λ'_0} i * λ_i`, summing over rows (counted from `0`). -/
theorem rowIndexSum_eq_sum_rowLen (μ : YoungDiagram) :
    μ.rowIndexSum = ∑ i ∈ range (μ.colLen 0), i * μ.rowLen i := by
  rw [rowIndexSum]
  have hmaps : ∀ c ∈ μ.cells, c.1 ∈ range (μ.colLen 0) := by
    intro c hc
    rw [mem_range, ← mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le c.2) ((mem_cells c).1 hc)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i _ ↦ ?_
  have hfib : μ.cells.filter (fun c ↦ c.1 = i) = {i} ×ˢ range (μ.rowLen i) := by
    ext ⟨r, s⟩
    simp only [mem_filter, mem_cells, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨rfl, mem_iff_lt_rowLen.1 hmem⟩
    · rintro ⟨rfl, hs⟩
      exact ⟨mem_iff_lt_rowLen.2 hs, rfl⟩
  rw [hfib, sum_product, sum_singleton, sum_const, card_range, smul_eq_mul, mul_comm]

/-- `∑ i ∈ range m, i = m.choose 2`. -/
private theorem sum_range_id_eq_choose_two (m : ℕ) :
    ∑ i ∈ range m, i = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- **Stanley's Proposition 1.8.3**: `n(λ) = ∑_{j < λ_0} C(λ'_j, 2)`. -/
theorem rowIndexSum_eq_sum_choose (μ : YoungDiagram) :
    μ.rowIndexSum = ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2 := by
  rw [rowIndexSum]
  have hmaps : ∀ c ∈ μ.cells, c.2 ∈ range (μ.rowLen 0) := by
    intro c hc
    rw [mem_range, ← mem_iff_lt_rowLen]
    exact μ.up_left_mem (Nat.zero_le c.1) le_rfl ((mem_cells c).1 hc)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ ↦ ?_
  have hfib : μ.cells.filter (fun c ↦ c.2 = j) = range (μ.colLen j) ×ˢ {j} := by
    ext ⟨r, s⟩
    simp only [mem_filter, mem_cells, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨mem_iff_lt_colLen.1 hmem, rfl⟩
    · rintro ⟨hr, rfl⟩
      exact ⟨mem_iff_lt_colLen.2 hr, rfl⟩
  rw [hfib, sum_product_right, sum_singleton, sum_range_id_eq_choose_two]

/-- For every natural number `m`, `m ^ 2 = m + 2 * m.choose 2`. -/
private theorem sq_eq_add_two_mul_choose_two (m : ℕ) :
    m ^ 2 = m + 2 * m.choose 2 := by
  rw [Nat.choose_two_right]
  have hmul : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rw [hmul]
  cases m with
  | zero => simp
  | succ k => simp; ring

/-- Column-squares identity: `∑_{j < λ_0} (λ'_j)² = |λ| + 2 n(λ)`. -/
theorem sum_sq_colLen (μ : YoungDiagram) :
    ∑ j ∈ range (μ.rowLen 0), μ.colLen j ^ 2 = μ.card + 2 * μ.rowIndexSum := by
  have hcard : μ.card = ∑ j ∈ range (μ.rowLen 0), μ.colLen j := by
    have hmaps : ∀ c ∈ μ.cells, c.2 ∈ range (μ.rowLen 0) := by
      intro c hc
      rw [mem_range, ← mem_iff_lt_rowLen]
      exact μ.up_left_mem (Nat.zero_le c.1) le_rfl ((mem_cells c).1 hc)
    rw [YoungDiagram.card, card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun j _ ↦ ?_
    have hfib : μ.cells.filter (fun c ↦ c.2 = j) = range (μ.colLen j) ×ˢ {j} := by
      ext ⟨r, s⟩
      simp only [mem_filter, mem_cells, mem_product, mem_singleton, mem_range]
      exact ⟨fun ⟨h, hs⟩ ↦ ⟨hs ▸ mem_iff_lt_colLen.1 h, hs⟩,
        fun ⟨hr, hs⟩ ↦ ⟨hs ▸ mem_iff_lt_colLen.2 hr, hs⟩⟩
    rw [hfib, card_product, card_range, card_singleton, mul_one]
  rw [rowIndexSum_eq_sum_choose, hcard, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ sq_eq_add_two_mul_choose_two (μ.colLen j)

end YoungDiagram

namespace Nat.Partition

/-- The multiplicity of `i + 1` in the conjugate partition is `λ_i - λ_{i + 1}` (Stanley's
`m_i(λ') = λ_i - λ_{i + 1}`, with `0`-indexed rows). -/
theorem count_conjugate_parts {n : ℕ} (μ : n.Partition) (i : ℕ) :
    μ.conjugate.parts.count (i + 1) =
      (YoungDiagram.ofPartition μ).rowLen i - (YoungDiagram.ofPartition μ).rowLen (i + 1) := by
  let D := YoungDiagram.ofPartition μ
  have hparts : μ.conjugate.parts = (D.transpose.rowLens : Multiset ℕ) := by
    have h := YoungDiagram.ofPartition_conjugate μ
    have hrow := congrArg YoungDiagram.rowLens h
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hrow
    have hms := congrArg ((↑) : List ℕ → Multiset ℕ) hrow
    rw [Multiset.sort_eq] at hms
    exact hms
  rw [hparts, Multiset.coe_count, YoungDiagram.rowLens, YoungDiagram.colLen_transpose,
    List.count_eq_countP, List.countP_map]
  have hcnt : (List.range (D.rowLen 0)).countP
        (fun j ↦ (D.transpose.rowLen j == i + 1)) =
      #{j ∈ range (D.rowLen 0) | D.colLen j = i + 1} := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      (List.nodup_range.filter _)]
    congr 1; ext j
    simp [YoungDiagram.rowLen_transpose]
  rw [show (fun x ↦ x == i + 1) ∘ D.transpose.rowLen = fun j ↦ D.transpose.rowLen j == i + 1 from
    rfl, hcnt]
  exact D.card_colLen_eq_succ i

/-- Dual multiplicity identity: the multiplicity of `i + 1` in `μ` is `λ'_i - λ'_{i + 1}`. -/
theorem count_parts_eq_sub_colLen {n : ℕ} (μ : n.Partition) (i : ℕ) :
    μ.parts.count (i + 1) =
      (YoungDiagram.ofPartition μ).colLen i - (YoungDiagram.ofPartition μ).colLen (i + 1) := by
  have h := count_conjugate_parts μ.conjugate i
  rw [conjugate_conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose] at h
  exact h

/-- Conjugation restricts to an equivalence between partitions of `n` with at most `k` parts and
partitions of `n` whose every part is at most `k`. -/
def conjugateBoundedEquiv (n k : ℕ) :
    {μ : n.Partition // μ.parts.card ≤ k} ≃ {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ k} where
  toFun μ := ⟨μ.val.conjugate,
    Multiset.sup_le.mp ((Nat.Partition.sup_conjugate_parts μ.val).trans_le μ.property)⟩
  invFun μ := ⟨μ.val.conjugate,
    (Nat.Partition.card_conjugate_parts μ.val).trans_le (Multiset.sup_le.mpr μ.property)⟩
  left_inv μ := Subtype.ext (Nat.Partition.conjugate_conjugate μ.val)
  right_inv μ := Subtype.ext (Nat.Partition.conjugate_conjugate μ.val)

/-- Conjugation restricts to an equivalence between partitions of `n` with exactly `k` parts and
partitions of `n` whose largest part is `k`. -/
def conjugateExactEquiv (n k : ℕ) :
    {μ : n.Partition // μ.parts.card = k} ≃ {μ : n.Partition // μ.parts.sup = k} where
  toFun μ := ⟨μ.val.conjugate, (Nat.Partition.sup_conjugate_parts μ.val).trans μ.property⟩
  invFun μ := ⟨μ.val.conjugate, (Nat.Partition.card_conjugate_parts μ.val).trans μ.property⟩
  left_inv μ := Subtype.ext (Nat.Partition.conjugate_conjugate μ.val)
  right_inv μ := Subtype.ext (Nat.Partition.conjugate_conjugate μ.val)

end Nat.Partition

namespace TauCeti

/-- The partition with multiplicity vector `s` partitions `s.sum (fun r k ↦ (r + 1) * k)`. -/
theorem fst_sigmaPartitionEquivFinsupp_symm_eq_sum (s : ℕ →₀ ℕ) :
    (sigmaPartitionEquivFinsupp.symm s).1 = s.sum fun r k ↦ (r + 1) * k := by
  rw [fst_sigmaPartitionEquivFinsupp_symm, Finsupp.weight_apply]
  refine Finsupp.sum_congr fun r _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- The partition with multiplicity vector `s` has `s.sum (fun _ k ↦ k)` parts. -/
theorem card_parts_sigmaPartitionEquivFinsupp_symm (s : ℕ →₀ ℕ) :
    Multiset.card (sigmaPartitionEquivFinsupp.symm s).2.parts = s.sum fun _ k ↦ k := by
  rw [parts_sigmaPartitionEquivFinsupp_symm, Multiset.card_map, Finsupp.card_toMultiset]
  rfl

end TauCeti
