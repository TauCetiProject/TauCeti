/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.ReversePlanePartition

/-!
# The Hillman–Grassl map

The Hillman–Grassl algorithm turns a reverse plane partition `π` of shape `μ` into a function on
the cells of `μ`. While `π` has a positive entry, it repeats the following step.

* Start at the bottom cell of the leftmost column `j₀` with a positive entry.
* From the cell `(i, j)` move up if the entry above is equal; otherwise move right if
  `(i, j + 1) ∈ μ`; otherwise stop, at the last cell of some row `i₁`.
* Subtract one from every entry on this path, and record the cell `(i₁, j₀)`.

The path has as many cells as the hook of the recorded cell, so each step lowers the size by a hook
length. Counting how often each cell is recorded gives a function `a` on the cells with
`|π| = ∑ u, a u * h u`, where `h u` is the hook length of `u`. This is the size identity behind
the product formula for the generating function of reverse plane partitions by size.

## Main definitions

* `TauCeti.ReversePlanePartition.hgPath`: the path from a given cell.
* `TauCeti.ReversePlanePartition.hgCell`, `TauCeti.ReversePlanePartition.hgStep`: the cell recorded
  by one step, and the reverse plane partition it leaves.
* `TauCeti.ReversePlanePartition.hgRecord`: the list of recorded cells.
* `TauCeti.ReversePlanePartition.hillmanGrassl`: the Hillman–Grassl map.

## Main results

* `TauCeti.ReversePlanePartition.eq_or_mem_of_mem_hgPath`: every cell of a path is its start or is
  reached from another of its cells by one of the two moves.
* `TauCeti.ReversePlanePartition.length_hgStartPath`: the path of a step has as many cells as the
  hook of the recorded cell.
* `TauCeti.ReversePlanePartition.size_hgStep_add`: a step lowers the size by that hook length.
* `TauCeti.ReversePlanePartition.exists_mem_hgStartPath_hgStep`: if two successive paths start in
  the same column, the second runs weakly above the first.
* `TauCeti.ReversePlanePartition.pairwise_hgRecord`: the cells are recorded with weakly increasing
  column and, within a column, weakly decreasing row.
* `TauCeti.ReversePlanePartition.hgRecord_eq_of_pairwise`: this order and the multiplicities
  determine the list of recorded cells.
* `TauCeti.ReversePlanePartition.size_eq_sum_hillmanGrassl`: the size identity.

## References

* A. P. Hillman and R. M. Grassl, *Reverse plane partitions and tableau hook numbers*,
  J. Combin. Theory Ser. A 21 (1976), 216–221.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, §7.22, the construction after Theorem 7.22.1.
* A. H. Morales, I. Pak and G. Panova, *Hook formulas for skew shapes I. q-analogues and
  bijections*, J. Combin. Theory Ser. A 154 (2018), 350–405, §5.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., §4.2.
-/

public section

namespace TauCeti

namespace ReversePlanePartition

variable {μ : YoungDiagram} (π : ReversePlanePartition μ) {i j k l : ℕ}

/-! ### Paths -/

/-- The Hillman–Grassl path in `π` from the cell `(i, j)`: it moves up when the entry above is
equal, otherwise right when `(i, j + 1) ∈ μ`, and otherwise stops. -/
def hgPath (i j : ℕ) : List (ℕ × ℕ) :=
  if 0 < i ∧ π (i - 1) j = π i j then (i, j) :: hgPath (i - 1) j
  else if (i, j + 1) ∈ μ then (i, j) :: hgPath i (j + 1)
  else [(i, j)]
termination_by i + (μ.rowLen 0 - j)
decreasing_by
  · omega
  · have := (YoungDiagram.mem_iff_lt_rowLen.mp ‹_›).trans_le (μ.rowLen_anti 0 i i.zero_le)
    omega

variable {π}

theorem hgPath_succ_of_eq (h : π i j = π (i + 1) j) :
    π.hgPath (i + 1) j = (i + 1, j) :: π.hgPath i j := by
  rw [hgPath, ite_eq_left ⟨i.succ_pos, h⟩, Nat.add_sub_cancel]

theorem hgPath_of_right_mem (h : 0 < i → π (i - 1) j ≠ π i j) (hm : (i, j + 1) ∈ μ) :
    π.hgPath i j = (i, j) :: π.hgPath i (j + 1) := by
  rw [hgPath, ite_eq_right (not_and.mpr h), ite_eq_left hm]

theorem hgPath_of_right_notMem (h : 0 < i → π (i - 1) j ≠ π i j) (hm : (i, j + 1) ∉ μ) :
    π.hgPath i j = [(i, j)] := by
  rw [hgPath, ite_eq_right (not_and.mpr h), ite_eq_right hm]

variable (π) in
/-- Induction along the paths of `π`, one case for each way a path continues from its first
cell. -/
@[elab_as_elim] theorem hgPath_induction {P : ℕ → ℕ → Prop}
    (up : ∀ i j, π i j = π (i + 1) j → P i j → P (i + 1) j)
    (right : ∀ i j, (0 < i → π (i - 1) j ≠ π i j) → (i, j + 1) ∈ μ → P i (j + 1) → P i j)
    (stop : ∀ i j, (0 < i → π (i - 1) j ≠ π i j) → (i, j + 1) ∉ μ → P i j) (i j : ℕ) :
    P i j := by
  induction i, j using hgPath.induct π with
  | case1 i j h ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.mpr h.1
    exact up i j h.2 ih
  | case2 i j h hm ih => exact right i j (not_and.mp h) hm ih
  | case3 i j h hm => exact stop i j (not_and.mp h) hm

@[simp] theorem hgPath_ne_nil (π : ReversePlanePartition μ) (i j : ℕ) : π.hgPath i j ≠ [] := by
  rw [hgPath]
  split_ifs <;> simp

@[simp] theorem mem_hgPath_self (π : ReversePlanePartition μ) (i j : ℕ) :
    (i, j) ∈ π.hgPath i j := by
  rw [hgPath]
  split_ifs <;> simp

@[simp] theorem head_hgPath (π : ReversePlanePartition μ) (i j : ℕ) :
    (π.hgPath i j).head (π.hgPath_ne_nil i j) = (i, j) := by
  grind [hgPath]

/-- A path is its start followed by the rest of the path. -/
@[simp] theorem cons_tail_hgPath (π : ReversePlanePartition μ) (i j : ℕ) :
    (i, j) :: (π.hgPath i j).tail = π.hgPath i j := by
  simpa using List.cons_head_tail (π.hgPath_ne_nil i j)

/-- Every cell of a path lies weakly above and weakly to the right of its start. -/
@[grind →] theorem le_of_mem_hgPath (h : (k, l) ∈ π.hgPath i j) : k ≤ i ∧ j ≤ l := by
  induction i, j using hgPath_induction π with
  | up i j he ih => rw [hgPath_succ_of_eq he] at h; grind
  | right i j he hm ih => rw [hgPath_of_right_mem he hm] at h; grind
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- A path from a cell of `μ` stays in `μ`. -/
theorem mem_of_mem_hgPath (hm : (i, j) ∈ μ) (h : (k, l) ∈ π.hgPath i j) : (k, l) ∈ μ := by
  induction i, j using hgPath_induction π with
  | up i j he ih =>
    have := μ.up_left_mem i.le_succ le_rfl hm
    grind [hgPath_succ_of_eq]
  | right i j he hm' ih => rw [hgPath_of_right_mem he hm'] at h; grind
  | stop i j he hm => grind [hgPath_of_right_notMem]

theorem nodup_hgPath (π : ReversePlanePartition μ) (i j : ℕ) : (π.hgPath i j).Nodup := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm ih => grind [hgPath_of_right_mem]
  | stop i j he hm => simp [hgPath_of_right_notMem he hm]

/-- The entry at the start of a path is at most every entry on the path. -/
theorem apply_le_of_mem_hgPath (h : (k, l) ∈ π.hgPath i j) : π i j ≤ π k l := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm ih =>
    have := π.row_weak j.le_succ hm
    grind [hgPath_of_right_mem]
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- Entries are constant on the part of a path in its first column. -/
theorem apply_eq_of_mem_hgPath (h : (k, j) ∈ π.hgPath i j) : π k j = π i j := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm _ => rw [hgPath_of_right_mem he hm] at h; grind
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- A path contains, with any cell, the cell above it when the two entries are equal. -/
theorem mem_hgPath_of_succ_mem (h : (k + 1, l) ∈ π.hgPath i j) (he : π k l = π (k + 1) l) :
    (k, l) ∈ π.hgPath i j := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq, mem_hgPath_self]
  | right i j he hm ih => grind [hgPath_of_right_mem]
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- A path contains, with any cell where it cannot move up, the cell to the right if there is
one. -/
theorem mem_hgPath_of_right_mem (h : (k, l) ∈ π.hgPath i j) (he : 0 < k → π (k - 1) l ≠ π k l)
    (hm : (k, l + 1) ∈ μ) : (k, l + 1) ∈ π.hgPath i j := by
  induction i, j using hgPath_induction π with
  | up i j he' ih => grind [hgPath_succ_of_eq]
  | right i j he' hm' ih => grind [hgPath_of_right_mem, mem_hgPath_self]
  | stop i j he' hm' => grind [hgPath_of_right_notMem]

/-- Every cell of a path is its start, or is reached from another cell of the path, by a move up
between equal entries or by a move right when no move up is possible. -/
theorem eq_or_mem_of_mem_hgPath (h : (k, l) ∈ π.hgPath i j) :
    (k, l) = (i, j) ∨ ((k + 1, l) ∈ π.hgPath i j ∧ π k l = π (k + 1) l) ∨
      ∃ m, l = m + 1 ∧ (k, m) ∈ π.hgPath i j ∧ (0 < k → π (k - 1) m ≠ π k m) := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm ih => grind [hgPath_of_right_mem]
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- The entries increase weakly along a path. -/
theorem apply_le_apply_of_mem_hgPath {k' l' : ℕ} (h : (k, l) ∈ π.hgPath i j)
    (h' : (k', l') ∈ π.hgPath i j) (hl : l ≤ l') : π k l ≤ π k' l' := by
  induction i, j using hgPath_induction π with
  | up i j he ih =>
    grind [hgPath_succ_of_eq, → apply_le_of_mem_hgPath, → apply_eq_of_mem_hgPath]
  | right i j he hm ih =>
    have := π.row_weak j.le_succ hm
    grind [hgPath_of_right_mem, → apply_le_of_mem_hgPath]
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- A path runs weakly upwards: its cells in a column are weakly below those in any later column. -/
theorem le_of_mem_hgPath_of_lt {k' l' : ℕ} (h : (k, l) ∈ π.hgPath i j)
    (h' : (k', l') ∈ π.hgPath i j) (hl : l < l') : k' ≤ k := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm ih => grind [hgPath_of_right_mem]
  | stop i j he hm => grind [hgPath_of_right_notMem]

/-- The entries on a path are constant in each column. -/
theorem apply_eq_apply_of_mem_hgPath {k' : ℕ} (h : (k, l) ∈ π.hgPath i j)
    (h' : (k', l) ∈ π.hgPath i j) : π k l = π k' l :=
  (apply_le_apply_of_mem_hgPath h h' le_rfl).antisymm (apply_le_apply_of_mem_hgPath h' h le_rfl)

/-- In each column the entries above a path that are not on it are strictly smaller than those on
it. -/
theorem apply_lt_of_lt_of_notMem_hgPath {k' : ℕ} (hm : (i, j) ∈ μ) (h : (k, l) ∈ π.hgPath i j)
    (hk : k' < k) (h' : (k', l) ∉ π.hgPath i j) : π k' l < π k l := by
  have hkl := mem_of_mem_hgPath hm h
  refine (π.col_weak hk.le hkl).lt_of_ne fun he => h' ?_
  clear h'
  induction k, hk using Nat.le_induction with
  | base => exact mem_hgPath_of_succ_mem h he
  | succ k hk ih =>
    have hkl' := μ.up_left_mem k.le_succ le_rfl hkl
    have h₁ := π.col_weak (Nat.le_of_succ_le hk) hkl'
    have h₂ : π k l ≤ π (k + 1) l := π.col_weak k.le_succ hkl
    exact ih (mem_hgPath_of_succ_mem h (by omega)) hkl' (by omega)

/-- The cells of a path in a column are consecutive. -/
theorem mem_hgPath_of_le_of_le {k' m : ℕ} (hm : (i, j) ∈ μ) (h : (k, l) ∈ π.hgPath i j)
    (h' : (k', l) ∈ π.hgPath i j) (hkm : k ≤ m) (hmk : m ≤ k') : (m, l) ∈ π.hgPath i j := by
  obtain rfl | hlt := hmk.eq_or_lt
  · exact h'
  by_contra hn
  exact ((apply_lt_of_lt_of_notMem_hgPath hm h' hlt hn).trans_eq
    (apply_eq_apply_of_mem_hgPath h' h)).not_ge
      (π.col_weak hkm (μ.up_left_mem hmk le_rfl (mem_of_mem_hgPath hm h')))

/-- When a path contains `(k, l + 1)` but not `(k, l)`, where the column `l` is not to the left of
the start, the entry at `(k, l)` is strictly smaller than the entry at `(k, l + 1)`. -/
theorem apply_lt_of_mem_hgPath_of_notMem (h : (k, l + 1) ∈ π.hgPath i j)
    (h' : (k, l) ∉ π.hgPath i j) (hl : j ≤ l) : π k l < π k (l + 1) := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq]
  | right i j he hm' ih =>
    have hm := μ.up_left_mem le_rfl j.le_succ hm'
    rw [hgPath_of_right_mem he hm'] at h h'
    have h : (k, l + 1) ∈ π.hgPath i (j + 1) := by grind
    obtain rfl | hl := hl.eq_or_lt
    · have hk : k < i := (le_of_mem_hgPath h).1.lt_of_ne (by grind)
      calc π k j ≤ π (i - 1) j :=
            π.col_weak (Nat.le_sub_one_of_lt hk) (μ.up_left_mem (i.sub_le 1) le_rfl hm)
        _ < π i j := (π.col_weak (i.sub_le 1) hm).lt_of_ne (he (k.zero_le.trans_lt hk))
        _ ≤ π i (j + 1) := π.row_weak j.le_succ hm'
        _ = π k (j + 1) := (apply_eq_of_mem_hgPath h).symm
    · exact ih h (by grind) hl
  | stop i j he hm => grind [hgPath_of_right_notMem]

variable (π) in
/-- The row in which the path from `(i, j)` ends. -/
def hgEndRow (i j : ℕ) : ℕ := ((π.hgPath i j).getLast (π.hgPath_ne_nil i j)).1

theorem hgEndRow_def (π : ReversePlanePartition μ) (i j : ℕ) :
    π.hgEndRow i j = ((π.hgPath i j).getLast (π.hgPath_ne_nil i j)).1 := (rfl)

theorem hgEndRow_succ_of_eq (h : π i j = π (i + 1) j) :
    π.hgEndRow (i + 1) j = π.hgEndRow i j := by
  simp [hgEndRow, hgPath_succ_of_eq h]

theorem hgEndRow_of_right_mem (h : 0 < i → π (i - 1) j ≠ π i j) (hm : (i, j + 1) ∈ μ) :
    π.hgEndRow i j = π.hgEndRow i (j + 1) := by
  simp [hgEndRow, hgPath_of_right_mem h hm]

theorem hgEndRow_of_right_notMem (h : 0 < i → π (i - 1) j ≠ π i j) (hm : (i, j + 1) ∉ μ) :
    π.hgEndRow i j = i := by
  simp [hgEndRow, hgPath_of_right_notMem h hm]

/-- A path from a cell of `μ` ends at the last cell of a row. -/
theorem getLast_hgPath (hm : (i, j) ∈ μ) :
    (π.hgPath i j).getLast (π.hgPath_ne_nil i j) =
      (π.hgEndRow i j, μ.rowLen (π.hgEndRow i j) - 1) := by
  refine Prod.ext (π.hgEndRow_def i j).symm ?_
  induction i, j using hgPath_induction π with
  | up i j he ih =>
    simpa [hgPath_succ_of_eq he, hgEndRow_succ_of_eq he] using
      ih (μ.up_left_mem i.le_succ le_rfl hm)
  | right i j he hm' ih =>
    simpa [hgPath_of_right_mem he hm', hgEndRow_of_right_mem he hm'] using ih hm'
  | stop i j he hm' =>
    simp only [hgPath_of_right_notMem he hm', hgEndRow_of_right_notMem he hm',
      List.getLast_singleton]
    rw [YoungDiagram.mem_iff_lt_rowLen] at hm hm'
    omega

theorem hgEndRow_mem_hgPath (hm : (i, j) ∈ μ) :
    (π.hgEndRow i j, μ.rowLen (π.hgEndRow i j) - 1) ∈ π.hgPath i j :=
  getLast_hgPath hm ▸ List.getLast_mem _

theorem hgEndRow_le (π : ReversePlanePartition μ) (i j : ℕ) : π.hgEndRow i j ≤ i :=
  (le_of_mem_hgPath (List.getLast_mem (π.hgPath_ne_nil i j))).1

/-- No cell of a path lies above the row in which the path ends. -/
theorem hgEndRow_le_of_mem_hgPath (h : (k, l) ∈ π.hgPath i j) : π.hgEndRow i j ≤ k := by
  induction i, j using hgPath_induction π with
  | up i j he ih => grind [hgPath_succ_of_eq, hgEndRow_succ_of_eq, hgEndRow_le]
  | right i j he hm ih => grind [hgPath_of_right_mem, hgEndRow_of_right_mem, hgEndRow_le]
  | stop i j he hm => grind [hgPath_of_right_notMem, hgEndRow_of_right_notMem]

theorem hgEndRow_mem (hm : (i, j) ∈ μ) : (π.hgEndRow i j, j) ∈ μ :=
  μ.up_left_mem (π.hgEndRow_le i j) le_rfl hm

/-- The number of cells of a path from a cell of `μ`, in terms of its start and the row where it
ends. -/
theorem length_hgPath (hm : (i, j) ∈ μ) :
    (π.hgPath i j).length = i - π.hgEndRow i j + (μ.rowLen (π.hgEndRow i j) - j) := by
  induction i, j using hgPath_induction π with
  | up i j he ih =>
    have := ih (μ.up_left_mem i.le_succ le_rfl hm)
    have := π.hgEndRow_le i j
    simp only [hgPath_succ_of_eq he, hgEndRow_succ_of_eq he, List.length_cons]
    omega
  | right i j he hm' ih =>
    have := YoungDiagram.mem_iff_lt_rowLen.mp (hgEndRow_mem (π := π) hm')
    simp only [hgPath_of_right_mem he hm', hgEndRow_of_right_mem he hm', List.length_cons, ih hm']
    omega
  | stop i j he hm' =>
    simp only [hgPath_of_right_notMem he hm', hgEndRow_of_right_notMem he hm',
      List.length_singleton]
    rw [YoungDiagram.mem_iff_lt_rowLen] at hm hm'
    omega

/-- The path from the bottom of the column `j` has as many cells as the hook of the cell in the
column `j` and the row where the path ends. For an empty column both numbers are one. -/
theorem length_hgPath_colLen_sub_one (π : ReversePlanePartition μ) (j : ℕ) :
    (π.hgPath (μ.colLen j - 1) j).length =
      μ.hookLength (π.hgEndRow (μ.colLen j - 1) j, j) := by
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  by_cases hm : (μ.colLen j - 1, j) ∈ μ
  · have := YoungDiagram.mem_iff_lt_rowLen.mp (hgEndRow_mem (π := π) hm)
    have := π.hgEndRow_le (μ.colLen j - 1) j
    rw [length_hgPath hm]
    omega
  · have hc : μ.colLen j = 0 := by rw [YoungDiagram.mem_iff_lt_colLen] at hm; omega
    have h0 : (0, j) ∉ μ := by simp [YoungDiagram.mem_iff_lt_colLen, hc]
    have h1 : (0, j + 1) ∉ μ := fun h => h0 (μ.up_left_mem le_rfl j.le_succ h)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h0
    simp only [hc, hgPath_of_right_notMem (π := π) (i := 0) (by simp) h1,
      hgEndRow_of_right_notMem (π := π) (i := 0) (by simp) h1, List.length_singleton]
    omega

/-- A path starting immediately to the left of a cell of `μ` contains the path from some cell of the
next column, weakly above. -/
private theorem exists_hgPath_succ_subset (hm : (i, j + 1) ∈ μ) :
    ∃ k ≤ i, π.hgPath k (j + 1) ⊆ π.hgPath i j := by
  induction i with
  | zero => exact ⟨0, le_rfl, hgPath_of_right_mem (by simp) hm ▸ List.subset_cons_self _ _⟩
  | succ i ih =>
    by_cases he : π i j = π (i + 1) j
    · obtain ⟨k, hk, h⟩ := ih (μ.up_left_mem i.le_succ le_rfl hm)
      exact ⟨k, hk.trans i.le_succ, hgPath_succ_of_eq he ▸ List.subset_cons_of_subset _ h⟩
    · exact ⟨i + 1, le_rfl,
        hgPath_of_right_mem (fun _ => he) hm ▸ List.subset_cons_self _ _⟩

/-- Suppose that whenever the path of `π` from `(i, j)` moves up, the two entries are also equal in
`ρ`. Then a path of `ρ` starting in the same column, weakly above `(i, j)`, runs weakly above the
path of `π`: it has a cell weakly above every cell of that path. -/
theorem exists_mem_hgPath_le {ρ : ReversePlanePartition μ} {m : ℕ}
    (h : ∀ k l, (k + 1, l) ∈ π.hgPath i j → π k l = π (k + 1) l → ρ k l = ρ (k + 1) l)
    (hk : k ≤ i) (hm : (m, l) ∈ π.hgPath i j) : ∃ m' ≤ m, (m', l) ∈ ρ.hgPath k j := by
  induction i, j using hgPath_induction π generalizing k with
  | up i j he ih =>
    have h' := fun k l hkl => h k l (hgPath_succ_of_eq he ▸ List.mem_cons_of_mem _ hkl)
    rw [hgPath_succ_of_eq he, List.mem_cons, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ | hm := hm
    · exact ⟨k, hk, mem_hgPath_self _ _ _⟩
    obtain rfl | hk := hk.eq_or_lt
    · obtain ⟨m', hm', h''⟩ := ih h' le_rfl hm
      rw [hgPath_succ_of_eq (h i j (mem_hgPath_self _ _ _) he)]
      exact ⟨m', hm', List.mem_cons_of_mem _ h''⟩
    · exact ih h' (Nat.le_of_lt_succ hk) hm
  | right i j he hr ih =>
    have h' := fun k l hkl => h k l (hgPath_of_right_mem he hr ▸ List.mem_cons_of_mem _ hkl)
    rw [hgPath_of_right_mem he hr, List.mem_cons, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ | hm := hm
    · exact ⟨k, hk, mem_hgPath_self _ _ _⟩
    obtain ⟨k', hk', hs⟩ := exists_hgPath_succ_subset (π := ρ) (μ.up_left_mem hk le_rfl hr)
    obtain ⟨m', hm', h''⟩ := ih h' (hk'.trans hk) hm
    exact ⟨m', hm', hs h''⟩
  | stop i j he hr =>
    rw [hgPath_of_right_notMem he hr, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨k, hk, mem_hgPath_self _ _ _⟩

/-- Under the hypotheses of `exists_mem_hgPath_le`, the path of `ρ` ends in a row weakly above the
row where the path of `π` ends. -/
theorem hgEndRow_le_hgEndRow {ρ : ReversePlanePartition μ}
    (h : ∀ k l, (k + 1, l) ∈ π.hgPath i j → π k l = π (k + 1) l → ρ k l = ρ (k + 1) l)
    (hk : k ≤ i) : ρ.hgEndRow k j ≤ π.hgEndRow i j := by
  obtain ⟨m, hm, h'⟩ := exists_mem_hgPath_le h hk (List.getLast_mem (π.hgPath_ne_nil i j))
  exact (hgEndRow_le_of_mem_hgPath h').trans hm

/-! ### The step -/

variable (π) in
/-- The column where a step of the algorithm starts: the leftmost column with a positive entry. For
`π = 0` it is `μ.rowLen 0`, the first empty column. -/
def hgStartCol : ℕ :=
  Nat.find (p := fun j => π (μ.colLen j - 1) j ≠ 0 ∨ μ.rowLen 0 ≤ j) ⟨_, .inr le_rfl⟩

/-- Entries to the left of the starting column vanish. -/
theorem apply_eq_zero_of_lt_hgStartCol (h : j < π.hgStartCol) (i : ℕ) : π i j = 0 := by
  by_cases hm : (i, j) ∈ μ
  · have hi := YoungDiagram.mem_iff_lt_colLen.mp hm
    have := π.col_weak (Nat.le_sub_one_of_lt hi)
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_one_lt_of_lt hi))
    grind [Nat.find_min _ h]
  · exact π.zeros hm

theorem hgStartCol_le (h : π i j ≠ 0) : π.hgStartCol ≤ j :=
  not_lt.mp fun hj => h (apply_eq_zero_of_lt_hgStartCol hj i)

/-- For `π ≠ 0`, the path of a step starts at a nonzero entry. -/
theorem apply_hgStartCol_ne_zero (h : π ≠ 0) :
    π (μ.colLen π.hgStartCol - 1) π.hgStartCol ≠ 0 := by
  refine (Nat.find_spec (p := fun j => π (μ.colLen j - 1) j ≠ 0 ∨ μ.rowLen 0 ≤ j) _).resolve_right
    fun hle => h (ext fun i j hm => ?_)
  exact apply_eq_zero_of_lt_hgStartCol ((YoungDiagram.mem_iff_lt_rowLen.mp
    (μ.up_left_mem i.zero_le le_rfl hm)).trans_le hle) i

/-- The starting column is the only column with a nonzero entry and only zeros to its left. -/
theorem hgStartCol_eq (h : ∀ i l, l < j → π i l = 0) (hj : π i j ≠ 0) : π.hgStartCol = j := by
  refine (hgStartCol_le hj).antisymm (not_lt.mp fun hlt => ?_)
  exact apply_hgStartCol_ne_zero (fun h0 => hj (by simp [h0])) (h _ _ hlt)

@[simp] theorem hgStartCol_zero : (0 : ReversePlanePartition μ).hgStartCol = μ.rowLen 0 := by
  simp [hgStartCol, Nat.find_eq_iff]

/-- The path of a step of the algorithm, from the bottom of the starting column. -/
abbrev hgStartPath (π : ReversePlanePartition μ) : List (ℕ × ℕ) :=
  π.hgPath (μ.colLen π.hgStartCol - 1) π.hgStartCol

/-- The cell recorded by a step of the algorithm: the row where its path ends and the column where
its path starts. This is a cell of `μ` when `π ≠ 0`. -/
def hgCell (π : ReversePlanePartition μ) : ℕ × ℕ :=
  (π.hgEndRow (μ.colLen π.hgStartCol - 1) π.hgStartCol, π.hgStartCol)

@[simp] theorem hgCell_fst (π : ReversePlanePartition μ) :
    π.hgCell.1 = π.hgEndRow (μ.colLen π.hgStartCol - 1) π.hgStartCol := (rfl)

@[simp] theorem hgCell_snd (π : ReversePlanePartition μ) : π.hgCell.2 = π.hgStartCol := (rfl)

theorem colLen_hgStartCol_sub_one_mem (h : π ≠ 0) : (μ.colLen π.hgStartCol - 1, π.hgStartCol) ∈ μ :=
  not_imp_comm.mp π.zeros (apply_hgStartCol_ne_zero h)

theorem hgCell_mem (h : π ≠ 0) : π.hgCell ∈ μ := hgEndRow_mem (colLen_hgStartCol_sub_one_mem h)

/-- Subtracting one along the path of a step preserves the inequality of horizontal neighbors. -/
private theorem ite_mem_hgStartPath_le_right (hm : (i, j + 1) ∈ μ) :
    (if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j) ≤
      if (i, j + 1) ∈ π.hgStartPath then π i (j + 1) - 1 else π i (j + 1) := by
  have hle := π.row_weak j.le_succ hm
  obtain hj | hj := lt_or_ge j π.hgStartCol
  · simp [apply_eq_zero_of_lt_hgStartCol hj]
  have : (i, j + 1) ∈ π.hgStartPath → (i, j) ∉ π.hgStartPath → π i j < π i (j + 1) :=
    fun h h' => apply_lt_of_mem_hgPath_of_notMem h h' hj
  grind

/-- Subtracting one along the path of a step preserves the inequality of vertical neighbors. -/
private theorem ite_mem_hgStartPath_le_below (hm : (i + 1, j) ∈ μ) :
    (if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j) ≤
      if (i + 1, j) ∈ π.hgStartPath then π (i + 1) j - 1 else π (i + 1) j := by
  have hle := π.col_weak i.le_succ hm
  have : (i + 1, j) ∈ π.hgStartPath → π i j = π (i + 1) j → (i, j) ∈ π.hgStartPath :=
    mem_hgPath_of_succ_mem
  grind

/-- One step of the Hillman–Grassl algorithm: subtract one from every entry on its path. -/
def hgStep (π : ReversePlanePartition μ) : ReversePlanePartition μ where
  entry i j := if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j
  row_weak' {i _ _} hjk hm :=
    monotoneOn_of_le_add_one (f := fun j => if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j)
      Set.ordConnected_Iic
      (fun _ _ _ hl => ite_mem_hgStartPath_le_right (μ.up_left_mem le_rfl hl hm)) hjk
      Set.self_mem_Iic hjk
  col_weak' {_ _ j} hik hm :=
    monotoneOn_of_le_add_one (f := fun i => if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j)
      Set.ordConnected_Iic
      (fun _ _ _ hl => ite_mem_hgStartPath_le_below (μ.up_left_mem hl le_rfl hm)) hik
      Set.self_mem_Iic hik
  zeros' h := by simp [h]

@[grind =] theorem hgStep_apply (π : ReversePlanePartition μ) (i j : ℕ) :
    π.hgStep i j = if (i, j) ∈ π.hgStartPath then π i j - 1 else π i j := (rfl)

theorem hgStep_apply_le (π : ReversePlanePartition μ) (i j : ℕ) :
    π.hgStep i j ≤ π i j := by grind

@[simp] theorem hgStep_zero : (0 : ReversePlanePartition μ).hgStep = 0 := by
  ext; simp [hgStep_apply]

/-- The path of a step has as many cells as the hook of the recorded cell. -/
theorem length_hgStartPath (π : ReversePlanePartition μ) :
    π.hgStartPath.length = μ.hookLength π.hgCell :=
  π.length_hgPath_colLen_sub_one _

theorem apply_pos_of_mem_hgStartPath (h : π ≠ 0) (hm : (i, j) ∈ π.hgStartPath) : 0 < π i j :=
  (Nat.pos_of_ne_zero (apply_hgStartCol_ne_zero h)).trans_le (apply_le_of_mem_hgPath hm)

/-- For `π ≠ 0`, a step lowers the size by the hook length of the recorded cell. -/
theorem size_hgStep_add (h : π ≠ 0) : π.hgStep.size + μ.hookLength π.hgCell = π.size := by
  have hlen : π.hgStartPath.length = ∑ c ∈ μ.cells, if c ∈ π.hgStartPath then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup (nodup_hgPath _ _ _), ← Finset.card_filter]
    congr 1
    ext ⟨i, j⟩
    simpa using mem_of_mem_hgPath (colLen_hgStartCol_sub_one_mem h)
  rw [← length_hgStartPath, hlen, size_eq_sum, size_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := apply_pos_of_mem_hgStartPath h (i := c.1) (j := c.2)
  grind

theorem size_hgStep_lt (h : π ≠ 0) : π.hgStep.size < π.size := by
  have := size_hgStep_add h
  have := μ.hookLength_pos π.hgCell
  omega

/-- The starting columns of successive steps increase weakly. -/
theorem hgStartCol_le_hgStartCol_hgStep (π : ReversePlanePartition μ) :
    π.hgStartCol ≤ π.hgStep.hgStartCol :=
  Nat.find_mono fun j => Or.imp_left fun h h0 =>
    h (Nat.le_zero.mp ((π.hgStep_apply_le _ j).trans_eq h0))

/-- The step keeps the entries equal along each move up of its path. -/
theorem hgStep_apply_eq_succ (hk : (k + 1, l) ∈ π.hgStartPath)
    (hkl : π k l = π (k + 1) l) : π.hgStep k l = π.hgStep (k + 1) l := by
  have := mem_hgPath_of_succ_mem hk hkl
  grind

/-- When two successive steps start in the same column, the second path runs weakly above the
first: it has a cell weakly above every cell of the first path. -/
theorem exists_mem_hgStartPath_hgStep (h : π.hgStep.hgStartCol = π.hgStartCol)
    (hm : (k, l) ∈ π.hgStartPath) : ∃ k' ≤ k, (k', l) ∈ π.hgStep.hgStartPath := by
  rw [hgStartPath, h]
  exact exists_mem_hgPath_le (fun _ _ => hgStep_apply_eq_succ) le_rfl hm

/-- When two successive steps start in the same column, the second path ends weakly above the
first. -/
theorem hgCell_hgStep_fst_le (h : π.hgStep.hgStartCol = π.hgStartCol) :
    π.hgStep.hgCell.1 ≤ π.hgCell.1 := by
  rw [hgCell_fst, hgCell_fst, h]
  exact hgEndRow_le_hgEndRow (fun _ _ => hgStep_apply_eq_succ) le_rfl

/-! ### The map -/

/-- The cells recorded by the Hillman–Grassl algorithm, in order. -/
def hgRecord (π : ReversePlanePartition μ) : List (ℕ × ℕ) :=
  if π.size = 0 then [] else π.hgCell :: hgRecord π.hgStep
termination_by π.size
decreasing_by exact size_hgStep_lt (size_eq_zero.not.mp ‹_›)

@[simp] theorem hgRecord_zero : (0 : ReversePlanePartition μ).hgRecord = [] := by
  simp [hgRecord]

theorem hgRecord_of_ne_zero (h : π ≠ 0) : π.hgRecord = π.hgCell :: π.hgStep.hgRecord := by
  rw [hgRecord, ite_eq_right (size_eq_zero.not.mpr h)]

/-- Induction along the Hillman–Grassl algorithm. -/
@[elab_as_elim] theorem hgStep_induction {P : ReversePlanePartition μ → Prop} (zero : P 0)
    (step : ∀ π, π ≠ 0 → P π.hgStep → P π) (π : ReversePlanePartition μ) : P π := by
  induction π using hgRecord.induct with
  | case1 π h => exact size_eq_zero.mp h ▸ zero
  | case2 π h ih => exact step π (size_eq_zero.not.mp h) ih

@[simp] theorem hgRecord_eq_nil_iff : π.hgRecord = [] ↔ π = 0 :=
  ⟨not_imp_not.mp fun h => by simp [hgRecord_of_ne_zero h], by rintro rfl; exact hgRecord_zero⟩

theorem mem_of_mem_hgRecord {c : ℕ × ℕ} (hc : c ∈ π.hgRecord) : c ∈ μ := by
  induction π using hgStep_induction with
  | zero => simp at hc
  | step π h ih =>
    rw [hgRecord_of_ne_zero h, List.mem_cons] at hc
    exact hc.elim (· ▸ hgCell_mem h) ih

/-- The cells are recorded with weakly increasing column and, within a column, weakly decreasing
row. -/
theorem pairwise_hgRecord (π : ReversePlanePartition μ) :
    π.hgRecord.Pairwise fun u v => u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1 := by
  have : IsTrans (ℕ × ℕ) fun u v => u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1 := ⟨by grind⟩
  rw [← List.isChain_iff_pairwise]
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    rw [hgRecord_of_ne_zero h]
    by_cases h' : π.hgStep = 0
    · simp [h']
    · rw [hgRecord_of_ne_zero h'] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      exact π.hgStartCol_le_hgStartCol_hgStep.lt_or_eq.imp_right fun he =>
        ⟨he, hgCell_hgStep_fst_le he.symm⟩

/-- The size is the sum of the hook lengths of the recorded cells. -/
theorem size_eq_sum_map_hgRecord (π : ReversePlanePartition μ) :
    π.size = (π.hgRecord.map μ.hookLength).sum := by
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    rw [hgRecord_of_ne_zero h, List.map_cons, List.sum_cons, ← ih, add_comm, size_hgStep_add h]

/-- The algorithm stops after at most `|π|` steps. -/
theorem length_hgRecord_le_size (π : ReversePlanePartition μ) :
    π.hgRecord.length ≤ π.size := by
  rw [size_eq_sum_map_hgRecord, ← List.length_map μ.hookLength]
  exact List.length_le_sum_of_one_le _ (by simp [Nat.succ_le_iff, YoungDiagram.hookLength_pos])

/-- The Hillman–Grassl map: the number of times the algorithm records each cell. -/
def hillmanGrassl (π : ReversePlanePartition μ) (u : μ.cells) : ℕ := π.hgRecord.count u.val

theorem hillmanGrassl_apply (π : ReversePlanePartition μ) (u : μ.cells) :
    π.hillmanGrassl u = π.hgRecord.count u.val := (rfl)

@[simp] theorem hillmanGrassl_zero : (0 : ReversePlanePartition μ).hillmanGrassl = 0 := by
  ext; simp [hillmanGrassl_apply]

/-- The record of `π` is the only list of cells of `μ` with the multiplicities `π.hillmanGrassl` and
with weakly increasing column and, within a column, weakly decreasing row. -/
theorem hgRecord_eq_of_pairwise {l : List (ℕ × ℕ)}
    (hl : l.Pairwise fun u v => u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1) (hμ : ∀ c ∈ l, c ∈ μ)
    (h : ∀ u : μ.cells, l.count u.val = π.hillmanGrassl u) : π.hgRecord = l := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => by grind) π.pairwise_hgRecord hl
    (List.perm_iff_count.mpr fun c => ?_)
  by_cases hc : c ∈ μ
  · rw [← hillmanGrassl_apply π ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩, ← h]
  · rw [List.count_eq_zero.mpr fun h' => hc (mem_of_mem_hgRecord h'),
      List.count_eq_zero.mpr fun h' => hc (hμ c h')]

/-- A step contributes one to the value at the recorded cell. -/
theorem hillmanGrassl_of_ne_zero (h : π ≠ 0) :
    π.hillmanGrassl = π.hgStep.hillmanGrassl + Pi.single ⟨π.hgCell, (YoungDiagram.mem_cells _).mpr
      (hgCell_mem h)⟩ 1 := by
  ext u
  simp only [hillmanGrassl_apply, hgRecord_of_ne_zero h, List.count_cons, Pi.add_apply,
    Pi.single_apply, Subtype.ext_iff, beq_iff_eq, eq_comm (a := u.val)]

/-- The size of `π` is the sum of the hook lengths, weighted by the Hillman–Grassl map. -/
theorem size_eq_sum_hillmanGrassl (π : ReversePlanePartition μ) :
    π.size = ∑ u : μ.cells, π.hillmanGrassl u * μ.hookLength u.val := by
  induction π using hgStep_induction with
  | zero => simp
  | step π h ih =>
    rw [← size_hgStep_add h, ih]
    simp [hillmanGrassl_of_ne_zero h, add_mul, Finset.sum_add_distrib, Pi.single_apply]

@[simp] theorem hillmanGrassl_eq_zero_iff : π.hillmanGrassl = 0 ↔ π = 0 :=
  ⟨fun h => size_eq_zero.mp (by simp [size_eq_sum_hillmanGrassl, h]),
    by rintro rfl; exact hillmanGrassl_zero⟩

end ReversePlanePartition

end TauCeti
