/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.ReversePlanePartition
import Mathlib.Order.Lattice.Nat

/-!
# The Hillman–Grassl map

The Hillman–Grassl map sends a reverse plane partition `π` of shape `μ` to a function from the
cells of `μ` to `ℕ`. It repeats the following step while `π` has a positive entry. Start at the
bottom of the leftmost column containing a positive entry. Move up while the entry above is equal
to the current one, otherwise move right, until neither move is possible. Lower the entries on this
path by one, and record the cell in the row where the path ends and the column where it starts.
The value of the map at a cell is the number of times the cell is recorded.

Hillman and Grassl proved that this map is a bijection onto all functions from the cells to `ℕ`.
Together with the size identity below, this gives the generating function of the reverse plane
partitions of shape `μ` by size as a product over the hook lengths of `μ`. The bijectivity is not
proved in this file.

The path is monotone, so it is described by the row `hgRow π j` in which it enters each column `j`
that it meets. Its cells in such a column are those in the rows from `hgRow π (j + 1)` to
`hgRow π j`.

## Main definitions

* `ReversePlanePartition.hgPath`: the cells of the path.
* `ReversePlanePartition.hgStep`: the reverse plane partition left after lowering the path.
* `ReversePlanePartition.hgCell`: the cell recorded by the path.
* `ReversePlanePartition.hgRecord`: the list of all recorded cells, in order.
* `ReversePlanePartition.hillmanGrassl`: the Hillman–Grassl map.

## Main results

* `ReversePlanePartition.bottom_mem_hgPath`, `ReversePlanePartition.up_mem_hgPath`,
  `ReversePlanePartition.right_mem_hgPath` and `ReversePlanePartition.rowEnd_mem_hgPath`: the path
  contains the cells visited by the rule above.
* `ReversePlanePartition.eq_or_mem_of_mem_hgPath`: every cell of the path is its start or is
  reached from another of its cells by that rule.
* `ReversePlanePartition.card_hgPath`: the path has as many cells as the hook of the recorded cell.
* `ReversePlanePartition.pairwise_hgRecord`: the cells are recorded with weakly increasing column
  and, within a column, weakly decreasing row.
* `ReversePlanePartition.size_eq_sum_hillmanGrassl`: the size of `π` is the sum of the hook
  lengths, weighted by the values of the map.

## References

* A. P. Hillman and R. M. Grassl, *Reverse plane partitions and tableau hook numbers*, J. Combin.
  Theory Ser. A 21 (1976), 216–221.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, §7.22, Theorem 7.22.1 and the construction
  after it (2nd ed., pp. 416–417).
* A. H. Morales, I. Pak and G. Panova, *Hook formulas for skew shapes I. q-analogues and
  bijections*, J. Combin. Theory Ser. A 154 (2018), 350–405, §5.1.
-/

public section

namespace TauCeti.ReversePlanePartition

open scoped Finset

variable {μ : YoungDiagram} (π : ReversePlanePartition μ) {i j k : ℕ}

/-! ### The path -/

/-- The highest row whose entry in column `j` equals the entry at the cell `(i, j)` of the diagram.
It is `i` if `(i, j)` is not a cell. -/
def blockTop (i j : ℕ) : ℕ :=
  if (i, j) ∈ μ then Nat.find (p := fun k => π k j = π i j) ⟨i, rfl⟩ else i

theorem blockTop_of_notMem (h : (i, j) ∉ μ) : π.blockTop i j = i := ite_eq_right h

theorem blockTop_le_of_eq (hm : (i, j) ∈ μ) (h : π k j = π i j) : π.blockTop i j ≤ k := by
  rw [blockTop, ite_eq_left hm]
  exact Nat.find_min' _ h

theorem blockTop_le (i j : ℕ) : π.blockTop i j ≤ i := by
  by_cases h : (i, j) ∈ μ
  · exact π.blockTop_le_of_eq h rfl
  · exact (π.blockTop_of_notMem h).le

@[simp] theorem apply_blockTop (i j : ℕ) : π (π.blockTop i j) j = π i j := by
  by_cases h : (i, j) ∈ μ
  · rw [blockTop, ite_eq_left h]
    exact Nat.find_spec (p := fun k => π k j = π i j) ⟨i, rfl⟩
  · rw [π.blockTop_of_notMem h]

/-- The entries from the top of the block down to the cell are all equal. -/
theorem apply_eq_of_blockTop_le (h : π.blockTop i j ≤ k) (hk : k ≤ i) : π k j = π i j := by
  by_cases hm : (i, j) ∈ μ
  · exact (π.col_weak hk hm).antisymm <|
      (π.apply_blockTop i j).symm.trans_le (π.col_weak h (μ.up_left_mem hk le_rfl hm))
  · rw [hk.antisymm (π.blockTop_of_notMem hm ▸ h)]

/-- Above the top of the block the entries are strictly smaller. -/
theorem apply_lt_of_lt_blockTop (hm : (i, j) ∈ μ) (h : k < π.blockTop i j) : π k j < π i j :=
  (π.col_weak (h.le.trans (π.blockTop_le i j)) hm).lt_of_ne
    fun he => h.not_ge (π.blockTop_le_of_eq hm he)

/-- The leftmost column containing a positive entry, where the Hillman–Grassl path starts. It is
`0` for the zero filling. -/
noncomputable def hgColumn : ℕ := sInf {j | ∃ i, π i j ≠ 0}

@[simp] theorem hgColumn_zero : (0 : ReversePlanePartition μ).hgColumn = 0 := by
  simp [hgColumn]

/-- The columns before the starting column are zero. -/
theorem apply_eq_zero_of_lt_hgColumn (h : j < π.hgColumn) (i : ℕ) : π i j = 0 := by
  by_contra hne
  exact Nat.notMem_of_lt_sInf h ⟨i, hne⟩

variable {π} in
/-- The starting column of a nonzero reverse plane partition contains a positive entry. -/
theorem exists_apply_hgColumn_ne_zero (h : π ≠ 0) : ∃ i, π i π.hgColumn ≠ 0 := by
  obtain ⟨i, hi⟩ := DFunLike.exists_ne h
  obtain ⟨j, hij⟩ := Function.ne_iff.mp hi
  exact Nat.sInf_mem (s := {j | ∃ i, π i j ≠ 0}) ⟨j, i, hij⟩

/-- The row in which the Hillman–Grassl path enters column `j`, for `j` beyond the starting column.
Up to the starting column it is the row where the path starts, and to the right of the path it is
the row where the path ends. -/
noncomputable def hgRow : ℕ → ℕ
  | 0 => μ.colLen π.hgColumn - 1
  | j + 1 => if j < π.hgColumn then μ.colLen π.hgColumn - 1 else π.blockTop (hgRow j) j

/-- The path starts at the bottom of its first column. -/
theorem hgRow_of_le (h : j ≤ π.hgColumn) : π.hgRow j = μ.colLen π.hgColumn - 1 := by
  cases j with
  | zero => rw [hgRow]
  | succ j => rw [hgRow, ite_eq_left (Nat.lt_of_succ_le h)]

/-- In each column the path climbs to the top of the block of equal entries. -/
theorem hgRow_succ (h : π.hgColumn ≤ j) : π.hgRow (j + 1) = π.blockTop (π.hgRow j) j := by
  rw [hgRow, ite_eq_right h.not_gt]

theorem hgRow_antitone : Antitone π.hgRow := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases lt_or_ge j π.hgColumn with h | h
  · rw [π.hgRow_of_le h, π.hgRow_of_le h.le]
  · exact (π.hgRow_succ h).trans_le (π.blockTop_le _ _)

/-- The cells of the Hillman–Grassl path: it starts at the bottom of the leftmost column containing
a positive entry, moves up while the entry above is equal, and otherwise moves right. For the zero
filling it starts in column `0`, and the algorithm does not use it. -/
noncomputable def hgPath : Finset (ℕ × ℕ) :=
  {c ∈ μ.cells | π.hgColumn ≤ c.2 ∧ π.hgRow (c.2 + 1) ≤ c.1 ∧ c.1 ≤ π.hgRow c.2}

theorem mem_hgPath : (i, j) ∈ π.hgPath ↔
    (i, j) ∈ μ ∧ π.hgColumn ≤ j ∧ π.hgRow (j + 1) ≤ i ∧ i ≤ π.hgRow j := by
  simp [hgPath]

theorem hgPath_subset_cells : π.hgPath ⊆ μ.cells := Finset.filter_subset _ _

variable {π}

/-- A column meeting the path is entered inside the diagram. -/
theorem hgRow_mem_of_mem_hgPath (h : (i, j) ∈ π.hgPath) : (π.hgRow j, j) ∈ μ := by
  obtain ⟨hm, hj, h₁, h₂⟩ := π.mem_hgPath.mp h
  by_contra hn
  rw [π.hgRow_succ hj, π.blockTop_of_notMem hn] at h₁
  exact hn (h₂.antisymm h₁ ▸ hm)

/-- The entries on the path are constant in each column. -/
theorem apply_eq_apply_hgRow (h : (i, j) ∈ π.hgPath) : π i j = π (π.hgRow j) j := by
  obtain ⟨-, hj, h₁, h₂⟩ := π.mem_hgPath.mp h
  exact π.apply_eq_of_blockTop_le (π.hgRow_succ hj ▸ h₁) h₂

/-- In each column the entries above the path are strictly smaller than those on it. -/
theorem apply_lt_of_lt_hgRow_succ (hj : π.hgColumn ≤ j) (hm : (π.hgRow j, j) ∈ μ)
    (hk : k < π.hgRow (j + 1)) : π k j < π (π.hgRow j) j :=
  π.apply_lt_of_lt_blockTop hm (π.hgRow_succ hj ▸ hk)

/-- Once it has left the diagram, the path stays in the same row. -/
theorem hgRow_eq_of_notMem (hj : π.hgColumn ≤ j) (hjk : j ≤ k) (h : (π.hgRow j, j) ∉ μ) :
    π.hgRow k = π.hgRow j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [π.hgRow_succ (hj.trans hk), ih, π.blockTop_of_notMem]
    exact fun hm => h (μ.up_left_mem le_rfl hk hm)

/-- If the path enters a column inside the diagram, it does so in the earlier columns too. -/
theorem hgRow_mem_of_le (hj : π.hgColumn ≤ j) (hjk : j ≤ k) (h : (π.hgRow k, k) ∈ μ) :
    (π.hgRow j, j) ∈ μ := by
  by_contra hn
  exact hn (μ.up_left_mem le_rfl hjk (hgRow_eq_of_notMem hj hjk hn ▸ h))

/-- The entries increase weakly along the path. -/
theorem apply_hgRow_le_apply_hgRow (hj : π.hgColumn ≤ j) (hjk : j ≤ k)
    (h : (π.hgRow k, k) ∈ μ) : π (π.hgRow j) j ≤ π (π.hgRow k) k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk' := hj.trans hk
    refine (ih (hgRow_mem_of_le hk' k.le_succ h)).trans ?_
    rw [← apply_blockTop, ← π.hgRow_succ hk']
    exact π.row_weak k.le_succ h

/-- The path of a nonzero reverse plane partition starts at a positive entry. -/
theorem apply_hgRow_hgColumn_pos (h : π ≠ 0) : 0 < π (π.hgRow π.hgColumn) π.hgColumn := by
  obtain ⟨i, hi⟩ := exists_apply_hgColumn_ne_zero h
  have := YoungDiagram.mem_iff_lt_colLen.mp (not_imp_comm.mp π.zeros hi)
  rw [π.hgRow_of_le le_rfl]
  exact (Nat.pos_of_ne_zero hi).trans_le <|
    π.col_weak (by omega) (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

/-- The path of a nonzero reverse plane partition starts in the diagram. -/
theorem hgRow_hgColumn_mem (h : π ≠ 0) : (π.hgRow π.hgColumn, π.hgColumn) ∈ μ :=
  not_imp_comm.mp π.zeros (apply_hgRow_hgColumn_pos h).ne'

/-- The path of a nonzero reverse plane partition contains the bottom cell of its first column. -/
theorem bottom_mem_hgPath (h : π ≠ 0) :
    (μ.colLen π.hgColumn - 1, π.hgColumn) ∈ π.hgPath := by
  rw [← π.hgRow_of_le le_rfl]
  exact π.mem_hgPath.mpr ⟨hgRow_hgColumn_mem h, le_rfl, π.hgRow_antitone (Nat.le_succ _), le_rfl⟩

/-- The path moves up when the entry above is equal. -/
theorem up_mem_hgPath (h : (i + 1, j) ∈ π.hgPath) (he : π i j = π (i + 1) j) :
    (i, j) ∈ π.hgPath := by
  obtain ⟨hm, hj, -, h₂⟩ := π.mem_hgPath.mp h
  refine π.mem_hgPath.mpr ⟨μ.up_left_mem i.le_succ le_rfl hm, hj, ?_, by omega⟩
  rw [π.hgRow_succ hj]
  exact π.blockTop_le_of_eq (hgRow_mem_of_mem_hgPath h) (he.trans (apply_eq_apply_hgRow h))

/-- The path moves right when it cannot move up and there is a cell to the right. -/
theorem right_mem_hgPath (h : (i, j) ∈ π.hgPath) (hn : i = 0 ∨ π (i - 1) j ≠ π i j)
    (hm : (i, j + 1) ∈ μ) : (i, j + 1) ∈ π.hgPath := by
  obtain ⟨hm', hj, h₁, h₂⟩ := π.mem_hgPath.mp h
  have hi : π.hgRow (j + 1) = i := by
    refine h₁.antisymm (not_lt.mp fun hlt => hn.elim (by omega) fun hne => hne ?_)
    rw [apply_eq_apply_hgRow h]
    exact apply_eq_apply_hgRow <| π.mem_hgPath.mpr
      ⟨μ.up_left_mem (Nat.sub_le _ _) le_rfl hm', hj, Nat.le_sub_one_of_lt hlt, by omega⟩
  exact π.mem_hgPath.mpr ⟨hm, hj.trans j.le_succ, hi ▸ π.hgRow_antitone (Nat.le_succ _), hi.ge⟩

/-- Every cell of the path is the bottom cell of the first column, or is reached from another cell
of the path, by a move up between equal entries or by a move right when no move up is possible. -/
theorem eq_or_mem_of_mem_hgPath (h : (i, j) ∈ π.hgPath) :
    (i, j) = (μ.colLen π.hgColumn - 1, π.hgColumn) ∨
      ((i + 1, j) ∈ π.hgPath ∧ π i j = π (i + 1) j) ∨
      ∃ k, j = k + 1 ∧ (i, k) ∈ π.hgPath ∧ (i = 0 ∨ π (i - 1) k ≠ π i k) := by
  obtain ⟨hm, hj, h₁, h₂⟩ := π.mem_hgPath.mp h
  rcases h₂.lt_or_eq with hlt | rfl
  · have h' : (i + 1, j) ∈ π.hgPath := π.mem_hgPath.mpr
      ⟨μ.up_left_mem hlt le_rfl (hgRow_mem_of_mem_hgPath h), hj, h₁.trans i.le_succ, hlt⟩
    exact .inr (.inl ⟨h', (apply_eq_apply_hgRow h).trans (apply_eq_apply_hgRow h').symm⟩)
  · rcases hj.eq_or_lt with rfl | hlt
    · exact .inl (by rw [π.hgRow_of_le le_rfl])
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
      have hk := Nat.le_of_lt_succ hlt
      have h' : (π.hgRow (k + 1), k) ∈ π.hgPath := π.mem_hgPath.mpr
        ⟨μ.up_left_mem le_rfl k.le_succ hm, hk, le_rfl, π.hgRow_antitone k.le_succ⟩
      refine .inr (.inr ⟨k, rfl, h', or_iff_not_imp_left.mpr fun h₀ => ne_of_lt ?_⟩)
      rw [apply_eq_apply_hgRow h']
      exact apply_lt_of_lt_hgRow_succ hk (hgRow_mem_of_mem_hgPath h') (by omega)

/-- Every entry on the path of a nonzero reverse plane partition is positive. -/
theorem apply_pos_of_mem_hgPath (h : π ≠ 0) (hm : (i, j) ∈ π.hgPath) : 0 < π i j := by
  rw [apply_eq_apply_hgRow hm]
  exact (apply_hgRow_hgColumn_pos h).trans_le <| apply_hgRow_le_apply_hgRow le_rfl
    (π.mem_hgPath.mp hm).2.1 (hgRow_mem_of_mem_hgPath hm)

/-! ### One step of the algorithm -/

variable (π)

/-- The reverse plane partition obtained by lowering the entries on the path by one. -/
noncomputable def hgStep : ReversePlanePartition μ where
  entry i j := if (i, j) ∈ π.hgPath then π i j - 1 else π i j
  row_weak' {i j k} hjk hm := by
    have hw := π.row_weak hjk hm
    split_ifs with h₁ h₂ h₂
    · omega
    · omega
    · rcases lt_or_ge j π.hgColumn with hj | hj
      · simp [π.apply_eq_zero_of_lt_hgColumn hj]
      · refine Nat.le_sub_one_of_lt ?_
        have hmk := hgRow_mem_of_mem_hgPath h₂
        have hmj := hgRow_mem_of_le hj hjk hmk
        have hi := (π.mem_hgPath.mp h₂).2.2.2
        have hlt : i < π.hgRow (j + 1) := not_le.mp fun h => h₁ <| π.mem_hgPath.mpr
          ⟨μ.up_left_mem le_rfl hjk hm, hj, h, hi.trans (π.hgRow_antitone hjk)⟩
        rw [apply_eq_apply_hgRow h₂]
        exact (apply_lt_of_lt_hgRow_succ hj hmj hlt).trans_le
          (apply_hgRow_le_apply_hgRow hj hjk hmk)
    · exact hw
  col_weak' {i k j} hik hm := by
    have hw := π.col_weak hik hm
    split_ifs with h₁ h₂ h₂
    · omega
    · omega
    · refine Nat.le_sub_one_of_lt ?_
      obtain ⟨-, hj, -, h₄⟩ := π.mem_hgPath.mp h₂
      rw [apply_eq_apply_hgRow h₂]
      refine apply_lt_of_lt_hgRow_succ hj (hgRow_mem_of_mem_hgPath h₂) (not_le.mp fun h => h₁ ?_)
      exact π.mem_hgPath.mpr ⟨μ.up_left_mem hik le_rfl hm, hj, h, hik.trans h₄⟩
    · exact hw
  zeros' h := by simp [h]

@[simp] theorem hgStep_apply (i j : ℕ) :
    π.hgStep i j = if (i, j) ∈ π.hgPath then π i j - 1 else π i j := (rfl)

@[simp] theorem hgStep_zero : (0 : ReversePlanePartition μ).hgStep = 0 :=
  ext fun i j _ => by simp

/-- The cell recorded by the path: the row where it ends and the column where it starts. For
the zero filling the algorithm records nothing. -/
noncomputable def hgCell : ℕ × ℕ := (π.hgRow (μ.rowLen 0), π.hgColumn)

theorem hgCell_fst : π.hgCell.1 = π.hgRow (μ.rowLen 0) := (rfl)

theorem hgCell_snd : π.hgCell.2 = π.hgColumn := (rfl)

variable {π}

/-- The path of a nonzero reverse plane partition starts in a column of the diagram. -/
theorem hgColumn_lt_rowLen_zero (h : π ≠ 0) : π.hgColumn < μ.rowLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl (hgRow_hgColumn_mem h))

/-- The cell recorded for a nonzero reverse plane partition lies in the diagram. -/
theorem hgCell_mem (h : π ≠ 0) : π.hgCell ∈ μ :=
  μ.up_left_mem (π.hgRow_antitone (hgColumn_lt_rowLen_zero h).le) le_rfl (hgRow_hgColumn_mem h)

/-- The path of a nonzero reverse plane partition contains the last cell of the row of the recorded
cell. -/
theorem rowEnd_mem_hgPath (h : π ≠ 0) :
    (π.hgCell.1, μ.rowLen π.hgCell.1 - 1) ∈ π.hgPath := by
  have hr : π.hgColumn < μ.rowLen π.hgCell.1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (hgCell_mem h)
  have hle := μ.rowLen_anti _ _ (Nat.zero_le π.hgCell.1)
  refine π.mem_hgPath.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), by omega, ?_,
    π.hgRow_antitone (by omega)⟩
  rw [Nat.sub_add_cancel (by omega)]
  refine le_of_not_gt fun hlt => hlt.ne ?_
  refine hgRow_eq_of_notMem hr.le hle fun hm => ?_
  exact (YoungDiagram.mem_iff_lt_rowLen.mp hm).not_ge (μ.rowLen_anti _ _ hlt.le)

/-- No cell of the path lies above the row of the recorded cell. -/
theorem hgCell_fst_le_of_mem_hgPath (h : (i, j) ∈ π.hgPath) : π.hgCell.1 ≤ i := by
  obtain ⟨hm, -, h₁, -⟩ := π.mem_hgPath.mp h
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hm)
  exact (π.hgRow_antitone (Nat.succ_le_of_lt hj)).trans h₁

private theorem card_hgPath_filter_snd_eq (hj : π.hgColumn ≤ j) (hm : (π.hgRow j, j) ∈ μ) :
    #{c ∈ π.hgPath | c.2 = j} = π.hgRow j + 1 - π.hgRow (j + 1) := by
  have : ({c ∈ π.hgPath | c.2 = j} : Finset (ℕ × ℕ)) =
      Finset.Icc (π.hgRow (j + 1)) (π.hgRow j) ×ˢ {j} := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, mem_hgPath, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, -, h⟩, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨μ.up_left_mem h.2 le_rfl hm, hj, h⟩, rfl⟩
  simp [this]

/-- The path of a nonzero reverse plane partition has as many cells as the hook of the cell it
records. -/
theorem card_hgPath (h : π ≠ 0) : #π.hgPath = μ.hookLength π.hgCell := by
  set m := μ.rowLen π.hgCell.1 with hm
  have hr : π.hgColumn < m := YoungDiagram.mem_iff_lt_rowLen.mp (hgCell_mem h)
  have hl : π.hgCell.1 < μ.colLen π.hgColumn := YoungDiagram.mem_iff_lt_colLen.mp (hgCell_mem h)
  have he := rowEnd_mem_hgPath h
  have hend : π.hgRow m = π.hgCell.1 := by
    refine le_antisymm ?_ (π.hgRow_antitone (μ.rowLen_anti _ _ (Nat.zero_le _)))
    exact Nat.sub_add_cancel (Nat.one_le_of_lt hr) ▸ (π.mem_hgPath.mp he).2.2.1
  -- The path meets the columns from `hgColumn` to `m - 1`.
  have hmaps : Set.MapsTo Prod.snd (π.hgPath : Set (ℕ × ℕ)) (Finset.Ico π.hgColumn m) :=
    fun c hc => Finset.mem_coe.mpr <| Finset.mem_Ico.mpr ⟨(π.mem_hgPath.mp hc).2.1,
      YoungDiagram.mem_iff_lt_rowLen.mp <|
        μ.up_left_mem (hgCell_fst_le_of_mem_hgPath hc) le_rfl (π.mem_hgPath.mp hc).1⟩
  -- The numbers of cells in these columns are the increments of
  -- `k ↦ k + (hgRow hgColumn - hgRow (hgColumn + k))`.
  have hmono : Monotone fun k =>
      k + (π.hgRow π.hgColumn - π.hgRow (π.hgColumn + k)) := fun a b hab =>
    Nat.add_le_add hab (Nat.sub_le_sub_left (π.hgRow_antitone (by omega)) _)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_Ico_eq_sum_range,
    Finset.sum_congr rfl fun k hk => ?_, Finset.sum_range_tsub hmono (m - π.hgColumn)]
  · simp only [add_zero, Nat.add_sub_cancel' hr.le, hend, π.hgRow_of_le le_rfl,
      YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hgCell_snd, ← hm]
    omega
  · have hk := Finset.mem_range.mp hk
    rw [card_hgPath_filter_snd_eq (Nat.le_add_right _ _) <|
      hgRow_mem_of_le (Nat.le_add_right _ _) (by omega) (hgRow_mem_of_mem_hgPath he)]
    have h₁ := π.hgRow_antitone (Nat.le_add_right π.hgColumn k)
    have h₂ : π.hgRow (π.hgColumn + k + 1) ≤ π.hgRow (π.hgColumn + k) :=
      π.hgRow_antitone (Nat.le_succ _)
    rw [← add_assoc]
    omega

/-- One step from a nonzero reverse plane partition lowers the size by the hook length of the
recorded cell. -/
theorem size_eq_size_hgStep_add (h : π ≠ 0) :
    π.size = π.hgStep.size + μ.hookLength π.hgCell := by
  have hc : #π.hgPath = ∑ c ∈ μ.cells, if c ∈ π.hgPath then 1 else 0 := by
    simp [Finset.inter_eq_right.mpr π.hgPath_subset_cells]
  rw [← card_hgPath h, hc, size_eq_sum, size_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hgStep_apply]
  split_ifs with hc
  · exact (Nat.sub_add_cancel (apply_pos_of_mem_hgPath h hc)).symm
  · rfl

/-- Each step from a nonzero reverse plane partition lowers the size. -/
theorem size_hgStep_lt (h : π ≠ 0) : π.hgStep.size < π.size := by
  have := μ.hookLength_pos π.hgCell
  have := size_eq_size_hgStep_add h
  omega

/-- To prove a property of all reverse plane partitions it suffices to prove it for the zero filling
and to deduce it for `π ≠ 0` from the filling left after one step of the algorithm. -/
@[elab_as_elim]
theorem hgStep_induction {motive : ReversePlanePartition μ → Prop} (zero : motive 0)
    (step : ∀ π, π ≠ 0 → motive π.hgStep → motive π) (π : ReversePlanePartition μ) :
    motive π := by
  induction hn : π.size using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    by_cases h : π = 0
    · exact h ▸ zero
    · exact step π h (ih _ (hn ▸ size_hgStep_lt h) _ rfl)

/-! ### The order of the recorded cells -/

/-- Successive paths start in weakly increasing columns. -/
theorem hgColumn_le_hgColumn_hgStep (h : π.hgStep ≠ 0) : π.hgColumn ≤ π.hgStep.hgColumn := by
  by_contra! hlt
  obtain ⟨i, hi⟩ := exists_apply_hgColumn_ne_zero h
  simp [π.apply_eq_zero_of_lt_hgColumn hlt] at hi

/-- If two successive paths start in the same column, the second runs weakly above the first. -/
theorem hgRow_hgStep_le (h : π.hgStep.hgColumn = π.hgColumn) (j : ℕ) :
    π.hgStep.hgRow j ≤ π.hgRow j := by
  rcases le_total j π.hgColumn with hj | hj
  · rw [π.hgRow_of_le hj, π.hgStep.hgRow_of_le (h ▸ hj), h]
  induction j, hj using Nat.le_induction with
  | base => rw [π.hgRow_of_le le_rfl, π.hgStep.hgRow_of_le h.ge, h]
  | succ j hj ih =>
    rw [π.hgStep.hgRow_succ (h.trans_le hj)]
    rcases le_or_gt (π.hgStep.hgRow j) (π.hgRow (j + 1)) with hle | hlt
    · exact (blockTop_le _ _ _).trans hle
    · have hm : (π.hgRow j, j) ∈ μ := by
        by_contra hn
        exact hlt.not_ge (ih.trans_eq (hgRow_eq_of_notMem hj j.le_succ hn).symm)
      have hp : ∀ i, π.hgRow (j + 1) ≤ i → i ≤ π.hgRow j → (i, j) ∈ π.hgPath := fun i h₁ h₂ =>
        π.mem_hgPath.mpr ⟨μ.up_left_mem h₂ le_rfl hm, hj, h₁, h₂⟩
      have h₁ := hp _ le_rfl (π.hgRow_antitone j.le_succ)
      have h₂ := hp _ hlt.le ih
      refine blockTop_le_of_eq _ (π.mem_hgPath.mp h₂).1 ?_
      rw [hgStep_apply, hgStep_apply, ite_eq_left h₁, ite_eq_left h₂, apply_eq_apply_hgRow h₁,
        apply_eq_apply_hgRow h₂]

/-- Successive paths record cells in weakly increasing column and, within a column, weakly
decreasing row. -/
theorem hgCell_snd_lt_or_fst_le (h : π.hgStep ≠ 0) : π.hgCell.2 < π.hgStep.hgCell.2 ∨
    π.hgCell.2 = π.hgStep.hgCell.2 ∧ π.hgStep.hgCell.1 ≤ π.hgCell.1 := by
  exact (hgColumn_le_hgColumn_hgStep h).lt_or_eq.imp_right fun he =>
    ⟨he, hgRow_hgStep_le he.symm _⟩

/-! ### The Hillman–Grassl map -/

/-- The cells recorded by the Hillman–Grassl algorithm, in order. -/
noncomputable def hgRecord (π : ReversePlanePartition μ) : List (ℕ × ℕ) :=
  if _h : π.size = 0 then [] else π.hgCell :: π.hgStep.hgRecord
termination_by π.size
decreasing_by exact size_hgStep_lt (mt size_eq_zero.mpr _h)

@[simp] theorem hgRecord_zero : (0 : ReversePlanePartition μ).hgRecord = [] := by
  rw [hgRecord, dite_eq_left size_zero]

theorem hgRecord_of_ne_zero (h : π ≠ 0) : π.hgRecord = π.hgCell :: π.hgStep.hgRecord := by
  rw [hgRecord, dite_eq_right (mt size_eq_zero.mp h)]

/-- The algorithm stops after at most `π.size` steps. -/
theorem length_hgRecord_le_size (π : ReversePlanePartition μ) : π.hgRecord.length ≤ π.size := by
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    rw [hgRecord_of_ne_zero h, List.length_cons]
    exact Nat.succ_le_of_lt (ih.trans_lt (size_hgStep_lt h))

/-- All recorded cells lie in the diagram. -/
theorem mem_of_mem_hgRecord {c : ℕ × ℕ} (hc : c ∈ π.hgRecord) : c ∈ μ := by
  induction π using hgStep_induction with
  | zero => simp at hc
  | step π h ih =>
    rw [hgRecord_of_ne_zero h, List.mem_cons] at hc
    exact hc.elim (fun hc => hc ▸ hgCell_mem h) ih

/-- The algorithm records cells in weakly increasing column and, within a column, weakly
decreasing row. -/
theorem pairwise_hgRecord (π : ReversePlanePartition μ) :
    π.hgRecord.Pairwise fun u v => u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1 := by
  let R : ℕ × ℕ → ℕ × ℕ → Prop := fun u v => u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1
  have : Trans R R R := ⟨by grind⟩
  suffices π.hgRecord.IsChain R from this.pairwise
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    rw [hgRecord_of_ne_zero h]
    by_cases h' : π.hgStep = 0
    · simp [h']
    · rw [hgRecord_of_ne_zero h'] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hgCell_snd_lt_or_fst_le h', ih⟩

/-- The Hillman–Grassl map: the value at a cell is the number of times the algorithm records it. -/
noncomputable def hillmanGrassl (π : ReversePlanePartition μ) : μ.cells → ℕ :=
  fun u => π.hgRecord.count u.val

theorem hillmanGrassl_apply (π : ReversePlanePartition μ) (u : μ.cells) :
    π.hillmanGrassl u = π.hgRecord.count u.val := (rfl)

@[simp] theorem hillmanGrassl_zero : (0 : ReversePlanePartition μ).hillmanGrassl = 0 := by
  ext u
  simp [hillmanGrassl_apply]

/-- Each step of the algorithm adds one at the recorded cell. -/
theorem hillmanGrassl_of_ne_zero (h : π ≠ 0) : π.hillmanGrassl =
    π.hgStep.hillmanGrassl + Pi.single ⟨π.hgCell, (μ.mem_cells _).mpr (hgCell_mem h)⟩ 1 := by
  ext u
  simp [hillmanGrassl_apply, hgRecord_of_ne_zero h, List.count_cons, Pi.single_apply,
    Subtype.ext_iff, eq_comm (a := u.val)]

/-- The size of a reverse plane partition is the sum of the hook lengths of the cells, each
multiplied by the value of the Hillman–Grassl map. -/
theorem size_eq_sum_hillmanGrassl (π : ReversePlanePartition μ) :
    π.size = ∑ u : μ.cells, π.hillmanGrassl u * μ.hookLength u.val := by
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    simp [size_eq_size_hgStep_add h, ih, hillmanGrassl_of_ne_zero h, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]

end TauCeti.ReversePlanePartition
