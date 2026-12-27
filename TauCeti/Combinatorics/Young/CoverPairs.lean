/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.Covers

import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Stanley's cover-pair bijection in Young's lattice

Building on `TauCeti.Combinatorics.Young.Covers` (which characterizes covers via addable cells and
counts the covers of a single diagram via `YoungDiagram.natCard_covBy`), this file proves Stanley's
cover-pair bijection: for an addable cell `c` of a Young diagram `μ`, deleting one row of length
`d = μ.rowLen c.1` (nothing when `d = 0`) gives a bijection from pairs `(μ, c)` with `|μ| = n` and
`μ.IsAddable c` onto partitions of `0, 1, …, n`. Consequently, the number of cover pairs `μ ⋖ ν` in
Young's lattice with `|μ| = n` is `p(0) + p(1) + ⋯ + p(n)`.

## Main definitions

* `YoungDiagram.coverPairPartition`: sends `(μ, c)` to the partition obtained by deleting one row
  of length `μ.rowLen c.1` from `μ.rowLens`.

## Main results

* `YoungDiagram.coverPairPartition_parts`: the parts of `coverPairPartition μ c` are
  `(μ.rowLens : Multiset ℕ).erase (μ.rowLen c.1)`.
* `YoungDiagram.coverPairPartition_fst`: the size of `coverPairPartition μ c` is
  `μ.card - μ.rowLen c.1`.
* `YoungDiagram.bijOn_coverPairPartition`: `coverPairPartition` maps
  `{p | p.1.card = n ∧ p.1.IsAddable p.2}` bijectively onto `{x : Σ j, j.Partition | x.1 ≤ n}`.
* `YoungDiagram.natCard_coverPairs`:
  `Nat.card {p : YoungDiagram × YoungDiagram // p.1.card = n ∧ p.1 ⋖ p.2} =
    ∑ j ∈ range (n + 1), Fintype.card j.Partition`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, second edition, Cambridge University Press,
  2023, Chapter 7, Supplementary Problem 1, pp. 575 and 626.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 3.21, Example 3.21.2(2) and Proposition 3.21.4.
-/

public section

open Finset

namespace YoungDiagram

/-- The cover-pair map: for a diagram `μ` and cell `c`, delete one row of length `μ.rowLen c.1`
from `μ.rowLens` (nothing when `μ.rowLen c.1 = 0`). -/
def coverPairPartition (μ : YoungDiagram) (c : ℕ × ℕ) : Σ j : ℕ, Nat.Partition j :=
  ⟨_, Nat.Partition.ofMultiset ((μ.rowLens : Multiset ℕ).erase (μ.rowLen c.1))⟩

/-- The parts of `coverPairPartition μ c` are the row lengths of `μ` with one copy of
`μ.rowLen c.1` removed. -/
@[simp]
theorem coverPairPartition_parts (μ : YoungDiagram) (c : ℕ × ℕ) :
    (coverPairPartition μ c).2.parts = (μ.rowLens : Multiset ℕ).erase (μ.rowLen c.1) := by
  simp only [coverPairPartition, Nat.Partition.ofMultiset_parts, Multiset.filter_eq_self]
  exact fun d hd ↦
    (μ.pos_of_mem_rowLens d (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hd))).ne'

/-- The size of `coverPairPartition μ c` is `μ.card - μ.rowLen c.1`. -/
@[simp]
theorem coverPairPartition_fst (μ : YoungDiagram) (c : ℕ × ℕ) :
    (coverPairPartition μ c).1 = μ.card - μ.rowLen c.1 := by
  have hsum := (coverPairPartition μ c).2.parts_sum
  rw [coverPairPartition_parts] at hsum
  rcases Nat.eq_zero_or_pos (μ.rowLen c.1) with h0 | hpos
  · rw [h0, Multiset.erase_of_notMem (Multiset.mem_coe.not.mpr μ.zero_notMem_rowLens),
      Multiset.sum_coe, sum_rowLens_eq_card] at hsum
    omega
  · have hmem : μ.rowLen c.1 ∈ (μ.rowLens : Multiset ℕ) :=
      Multiset.mem_coe.mpr (rowLen_mem_rowLens_iff.mpr hpos)
    have herase := Multiset.sum_erase hmem
    rw [Multiset.sum_coe, sum_rowLens_eq_card] at herase
    omega

/-- `coverPairPartition` is injective on pairs `(μ, c)` of size `n` with `c` addable to `μ`. -/
private theorem coverPairPartition_injOn (n : ℕ) :
    Set.InjOn (fun p : YoungDiagram × (ℕ × ℕ) ↦ coverPairPartition p.1 p.2)
      {p | p.1.card = n ∧ p.1.IsAddable p.2} := by
  intro ⟨μ₁, c₁⟩ h₁ ⟨μ₂, c₂⟩ h₂ heq
  have hfst : (coverPairPartition μ₁ c₁).1 = (coverPairPartition μ₂ c₂).1 :=
    congrArg Sigma.fst heq
  have hrow_eq : μ₁.rowLen c₁.1 = μ₂.rowLen c₂.1 := by
    rw [coverPairPartition_fst, coverPairPartition_fst, h₁.1, h₂.1] at hfst
    have := h₁.1 ▸ μ₁.rowLen_le_card c₁.1
    have := h₂.1 ▸ μ₂.rowLen_le_card c₂.1
    omega
  have hparts : (μ₁.rowLens : Multiset ℕ).erase (μ₁.rowLen c₁.1) =
      (μ₂.rowLens : Multiset ℕ).erase (μ₂.rowLen c₂.1) := by
    rw [← coverPairPartition_parts, ← coverPairPartition_parts]
    exact TauCeti.sigmaPartition_ext_iff.mp heq
  have hμ : μ₁ = μ₂ := coe_rowLens_injective <| by
    rcases Nat.eq_zero_or_pos (μ₁.rowLen c₁.1) with h0 | hpos
    · have h0' : μ₂.rowLen c₂.1 = 0 := hrow_eq ▸ h0
      rwa [h0, h0',
        Multiset.erase_of_notMem (Multiset.mem_coe.not.mpr μ₁.zero_notMem_rowLens),
        Multiset.erase_of_notMem (Multiset.mem_coe.not.mpr μ₂.zero_notMem_rowLens)] at hparts
    · have hm1 : μ₁.rowLen c₁.1 ∈ (μ₁.rowLens : Multiset ℕ) :=
        Multiset.mem_coe.mpr (rowLen_mem_rowLens_iff.mpr hpos)
      have hm2 : μ₂.rowLen c₂.1 ∈ (μ₂.rowLens : Multiset ℕ) :=
        Multiset.mem_coe.mpr (rowLen_mem_rowLens_iff.mpr (hrow_eq ▸ hpos))
      have hcons := congrArg (μ₁.rowLen c₁.1 ::ₘ ·) hparts
      rwa [Multiset.cons_erase hm1, hrow_eq, Multiset.cons_erase hm2] at hcons
  subst hμ
  exact Prod.ext rfl (h₁.2.eq_of_rowLen_eq h₂.2 hrow_eq)

/-- Every partition of `j ≤ n` lies in the image of `coverPairPartition` on size-`n` addable
pairs. -/
private theorem coverPairPartition_surjOn (n : ℕ) :
    Set.SurjOn (fun p : YoungDiagram × (ℕ × ℕ) ↦ coverPairPartition p.1 p.2)
      {p | p.1.card = n ∧ p.1.IsAddable p.2} {x | x.1 ≤ n} := by
  intro ⟨j, ν⟩ hj
  have hj' : j ≤ n := Set.mem_ofPred_eq.mp hj
  set d := n - j
  let π : n.Partition := Nat.Partition.ofSums n (d ::ₘ ν.parts) (by
    rw [Multiset.sum_cons, ν.parts_sum]; omega)
  have hπ_parts : π.parts = if d = 0 then ν.parts else d ::ₘ ν.parts := by
    have hfilt : ν.parts.filter (· ≠ 0) = ν.parts :=
      Multiset.filter_eq_self.mpr fun p hp ↦ (ν.parts_pos hp).ne'
    by_cases hd : d = 0 <;> simp [π, hd, hfilt]
  let μ := ofPartition π
  have hrowLens : (μ.rowLens : Multiset ℕ) = π.parts := by
    rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq π.parts (· ≥ ·)]
  have hd_mem : d = 0 ∨ d ∈ μ.rowLens := by
    by_cases hd : d = 0
    · exact .inl hd
    · refine .inr (Multiset.mem_coe.mp ?_)
      rw [hrowLens, hπ_parts]
      simp [hd]
  obtain ⟨c, hc, hrow⟩ := exists_isAddable_rowLen_eq_iff.mpr hd_mem
  refine ⟨(μ, c), ⟨card_ofPartition π, hc⟩, ?_⟩
  apply TauCeti.sigmaPartition_ext
  rw [coverPairPartition_parts, hrowLens, hπ_parts, hrow]
  by_cases hd : d = 0
  · simp [hd, Multiset.erase_of_notMem (Multiset.count_eq_zero.mp ν.count_parts_zero)]
  · simp [hd]

/-- On pairs `(μ, c)` with `|μ| = n` and `c` addable, `coverPairPartition` is a bijection onto
the partitions of all numbers `j ≤ n`. -/
theorem bijOn_coverPairPartition (n : ℕ) :
    Set.BijOn (fun p : YoungDiagram × (ℕ × ℕ) ↦ coverPairPartition p.1 p.2)
      {p | p.1.card = n ∧ p.1.IsAddable p.2} {x | x.1 ≤ n} :=
  ⟨fun ⟨μ, c⟩ ⟨hcard, _⟩ ↦ by
      simp only [Set.mem_ofPred_eq, coverPairPartition_fst, hcard]
      exact Nat.sub_le _ _,
    coverPairPartition_injOn n, coverPairPartition_surjOn n⟩

/-- The number of cover pairs `μ ⋖ ν` in Young's lattice with `|μ| = n` is
`p(0) + p(1) + ⋯ + p(n)`. -/
theorem natCard_coverPairs (n : ℕ) :
    Nat.card {p : YoungDiagram × YoungDiagram // p.1.card = n ∧ p.1 ⋖ p.2} =
      ∑ j ∈ range (n + 1), Fintype.card j.Partition := by
  have heq1 : {p : YoungDiagram × YoungDiagram // p.1.card = n ∧ p.1 ⋖ p.2} ≃
      {p : YoungDiagram × (ℕ × ℕ) // p.1.card = n ∧ p.1.IsAddable p.2} :=
    { toFun := fun ⟨⟨μ, ν⟩, hcard, hcov⟩ ↦
        ⟨(μ, (μ.addableEquivCovBy.symm ⟨ν, hcov⟩).val), hcard,
          (μ.addableEquivCovBy.symm ⟨ν, hcov⟩).property⟩
      invFun := fun ⟨⟨μ, c⟩, hcard, hadd⟩ ↦
        ⟨(μ, (μ.addableEquivCovBy ⟨c, hadd⟩).val), hcard,
          (μ.addableEquivCovBy ⟨c, hadd⟩).property⟩
      left_inv := fun ⟨⟨μ, ν⟩, _, hcov⟩ ↦ Subtype.ext <| Prod.ext rfl <|
        congrArg Subtype.val (μ.addableEquivCovBy.apply_symm_apply ⟨ν, hcov⟩)
      right_inv := fun ⟨⟨μ, c⟩, _, hadd⟩ ↦ Subtype.ext <| Prod.ext rfl <|
        congrArg Subtype.val (μ.addableEquivCovBy.symm_apply_apply ⟨c, hadd⟩) }
  rw [Nat.card_congr (heq1.trans (bijOn_coverPairPartition n).equiv),
    Nat.subtype_card ((range (n + 1)).sigma fun _ ↦ univ) (by simp),
    Finset.card_sigma]
  simp only [Finset.card_univ]

end YoungDiagram
