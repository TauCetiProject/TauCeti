/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Enumerative.Rook.Ferrers
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.Combinatorics.Enumerative.DyckWord.YoungDiagram
import TauCeti.Combinatorics.Young.DistinctRows

/-!
# Classes of rook equivalent Ferrers boards

Two boards are rook equivalent when, for every `k`, they have the same number of placements of `k`
nonattacking rooks. This file describes the class of the Ferrers boards, that is, the sets of cells
of Young diagrams, which are rook equivalent to a given one: the class is finite, its size is a
product of multiset coefficients, and exactly one of its members has pairwise distinct nonzero row
lengths.

## Main results

* `YoungDiagram.finite_setOf_rookNumber_cells_eq`: finitely many Young diagrams have the rook
  numbers of a given one.
* `YoungDiagram.ncard_setOf_rookNumber_cells_eq`: their number, as a product of multiset
  coefficients in which `m` rows are taken into account, empty rows included.
  `YoungDiagram.ncard_setOf_rookNumber_cells_eq_prod_range` is a version in which `m` can be smaller
  by one.
* `YoungDiagram.existsUnique_rookNumber_cells_eq_and_strictAntiOn`: exactly one of them has pairwise
  distinct nonzero row lengths.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4, Theorem 2.4.4 and Corollary 2.4.5.
* J. R. Goldman, J. T. Joichi and D. E. White, *Rook theory I: Rook equivalence of Ferrers boards*,
  Proc. Amer. Math. Soc. 52 (1975), 485–492.
* C. Defant, AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean`. The results of this file
  correspond to `EnumerativeCombinatorics.setOf_rookPolynomial_ferrersBoard_eq_finite`,
  `EnumerativeCombinatorics.length_le_of_rookPolynomial_ferrersBoard_eq`,
  `EnumerativeCombinatorics.numSameRook_eq_prod_multichoose` and
  `EnumerativeCombinatorics.existsUnique_strictMono_ferrersBoard`, which are about weakly increasing
  lists of column heights instead of Young diagrams, and the derivations follow the ones given
  there. The proof of `YoungDiagram.colLen_zero_le_of_rookNumber_cells_eq` follows that of
  `EnumerativeCombinatorics.length_le_of_shift_multiset_eq` in
  `EnumerativeCombinatorics/InclusionExclusion/ShiftedSequence.lean`.
-/

public section

open Finset

namespace YoungDiagram

variable {μ ν : YoungDiagram} {m : ℕ}

/-- **Finitely many Young diagrams have the rook numbers of a given one.** -/
theorem finite_setOf_rookNumber_cells_eq (μ : YoungDiagram) :
    {ν : YoungDiagram | ∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k}.Finite :=
  have : Finite {ν : YoungDiagram | ν.card = μ.card} := .of_equiv _ equivPartition.symm
  (Set.toFinite {ν : YoungDiagram | ν.card = μ.card}).subset fun _ h ↦ by simpa using h 1

/-- If `μ` lies inside the staircase with rows `m, …, 2, 1`, then every Young diagram with the rook
numbers of `μ` has at most `m` rows. -/
theorem colLen_zero_le_of_rookNumber_cells_eq (hm : ∀ j < μ.colLen 0, μ.rowLen j + j ≤ m)
    (h : ∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k) : ν.colLen 0 ≤ m := by
  have hμ : μ.colLen 0 ≤ m := not_lt.1 fun hlt ↦ by
    have := hm m hlt
    have := rowLen_pos_iff.2 hlt
    omega
  by_contra! hν
  -- Let `d` be the value of `ν.rowLen j + j` at the last nonempty row `j = i`. Then
  -- `d ≥ ν.colLen 0`, so `ν` takes the value `d` also at the empty row `d`, while `μ` takes the
  -- value `d > m` only at the empty row `d`.
  set i := ν.colLen 0 - 1
  set d := ν.rowLen i + i with hd
  have hpos : 0 < ν.rowLen i := rowLen_pos_iff.2 (by omega)
  have hcount := congrArg (Multiset.count d) <|
    (rookNumber_cells_eq_iff (m := d + 1) (by omega) (by omega)).1 h
  simp only [Multiset.count_map, ← filter_val, card_val] at hcount
  have hle : #{j ∈ range (d + 1) | d = μ.rowLen j + j} ≤ 1 := card_le_one_iff_subset_singleton.2
    ⟨d, fun j hj ↦ by
      have hj := (mem_filter.1 hj).2
      have := hm j
      have := rowLen_eq_zero_iff (μ := μ) (i := j)
      exact mem_singleton.2 (by omega)⟩
  have hlt : 1 < #{j ∈ range (d + 1) | d = ν.rowLen j + j} := one_lt_card.2
    ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), hd⟩, d,
      mem_filter.2 ⟨mem_range.2 d.lt_succ_self, by
        rw [rowLen_eq_zero_iff.2 (show ν.colLen 0 ≤ d by omega), zero_add]⟩, by omega⟩
  omega

/-- If `μ` has at most `m` rows and equality of the rook numbers forces `ν` to have at most `m`
rows, then `ν` has the rook numbers of `μ` if and only if it has at most `m` rows and the same
multiset of values `rowLen j + j`, for `j < m`. -/
private theorem rookNumber_cells_eq_iff_colLen_zero_le_and (hμ : μ.colLen 0 ≤ m)
    (hν : (∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k) → ν.colLen 0 ≤ m) :
    (∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k) ↔ ν.colLen 0 ≤ m ∧
      (range m).val.map (fun j ↦ ν.rowLen j + j) = (range m).val.map fun j ↦ μ.rowLen j + j :=
  (and_iff_right_of_imp hν).symm.trans (and_congr_right fun h ↦ rookNumber_cells_eq_iff h hμ)

/-- **The number of Young diagrams with given rook numbers**, for a diagram `μ` inside the staircase
with rows `m - 1, …, 1, 0`. It is `∏_{i < m} ((aᵢ, aᵢ₊₁))`, where `aᵢ` is the number of `j < m` with
`μ.rowLen j + j + 1 + i = m` and `((a, b)) = Nat.multichoose a b`. -/
theorem ncard_setOf_rookNumber_cells_eq_prod_range (hm : ∀ j < μ.colLen 0, μ.rowLen j + j < m) :
    {ν : YoungDiagram | ∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k}.ncard =
      ∏ i ∈ range m, Nat.multichoose #{j ∈ range m | μ.rowLen j + j + 1 + i = m}
        #{j ∈ range m | μ.rowLen j + j + 1 + (i + 1) = m} := by
  have hm' j (hj : j < μ.colLen 0) : μ.rowLen j + j ≤ m := (hm j hj).le
  have hμ : μ.colLen 0 ≤ m := colLen_zero_le_of_rookNumber_cells_eq hm' fun _ ↦ rfl
  simp only [rookNumber_cells_eq_iff_colLen_zero_le_and hμ
    (colLen_zero_le_of_rookNumber_cells_eq hm')]
  rw [ncard_setOf_map_rowLen_add_eq (by simp)]
  · simp only [Multiset.countP_map, ← filter_val, card_val]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    have := hm j
    have := rowLen_eq_zero_iff (μ := μ) (i := j)
    have := mem_range.1 hj
    omega

/-- **The number of Young diagrams with given rook numbers** (Goldman–Joichi–White). Let `m` be such
that `μ.rowLen j + j + 2 ≤ m` for every nonempty row `j` of `μ`, and let `aᵢ` be the number of
`j < m` with `μ.rowLen j + j + 1 + i = m`. Then the number of Young diagrams with the rook numbers
of `μ` is `∏_{1 ≤ i ≤ m} ((aᵢ, aᵢ₊₁))`, where `((a, b)) = Nat.multichoose a b`. -/
theorem ncard_setOf_rookNumber_cells_eq (hm : ∀ j < μ.colLen 0, μ.rowLen j + j + 2 ≤ m) :
    {ν : YoungDiagram | ∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k}.ncard =
      ∏ i ∈ Icc 1 m, Nat.multichoose #{j ∈ range m | μ.rowLen j + j + 1 + i = m}
        #{j ∈ range m | μ.rowLen j + j + 1 + (i + 1) = m} := by
  rw [ncard_setOf_rookNumber_cells_eq_prod_range (m := m) fun j hj ↦ by
    have := hm j hj
    omega]
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp
  -- The two products differ in the factors for `i = 0` and `i = m`, which are equal to `1`.
  have hlast : #{j ∈ range m | μ.rowLen j + j + 1 + (m + 1) = m} = 0 :=
    card_filter_eq_zero_iff.2 fun j _ ↦ by omega
  have hzero : #{j ∈ range m | μ.rowLen j + j + 1 + 0 = m} = 1 := by
    refine card_eq_one.2 ⟨m - 1, ?_⟩
    ext j
    have := hm j
    have := rowLen_eq_zero_iff (μ := μ) (i := j)
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [prod_range_eq_mul_Ico _ h0, hzero, Nat.multichoose_one, one_mul,
    ← prod_Ico_mul_eq_prod_Icc h0, hlast, Nat.multichoose_zero_right, mul_one]

/-- **Exactly one Young diagram with the rook numbers of `μ` has pairwise distinct nonzero row
lengths.** -/
theorem existsUnique_rookNumber_cells_eq_and_strictAntiOn (μ : YoungDiagram) :
    ∃! ν : YoungDiagram, (∀ k, ν.cells.rookNumber k = μ.cells.rookNumber k) ∧
      StrictAntiOn ν.rowLen (Set.Iio (ν.colLen 0)) := by
  refine (existsUnique_congr fun ν ↦ ?_).2
    (existsUnique_map_rowLen_add_eq_and_strictAntiOn μ μ.card)
  rw [rookNumber_cells_eq_iff_colLen_zero_le_and (μ.colLen_le_card 0) fun h ↦
    (ν.colLen_le_card 0).trans_eq (by simpa using h 1), and_assoc]

end YoungDiagram
