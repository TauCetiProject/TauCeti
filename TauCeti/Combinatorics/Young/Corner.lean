/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.Max
public import TauCeti.Combinatorics.Young.Diagram

/-!
# Corners of a Young diagram

A *corner* of a Young diagram `μ` is a cell of `μ` with neither the cell to its right nor the cell
below it in `μ`.  Equivalently, the corners are the maximal cells of `μ`
(`YoungDiagram.IsCorner.eq_of_le`): they are exactly the cells `c` for which removing `c`
alone leaves a set of cells that is still a Young diagram.  So they index the ways of building `μ`
one cell at a time, and hence the recursions that count standard Young tableaux.  The corners are
also exactly the cells of hook length `1`, which is
`YoungDiagram.isCorner_iff_hookLength_eq_one` in
`TauCeti.Combinatorics.Young.HookLength.Basic`, downstream of this file.

Deletion is `YoungDiagram.erase`.  It is defined without any hypothesis on the cell — it
removes the whole principal upper set of `c`, that is `c` together with every cell weakly below and
to the right of it — so that it can be summed over the corners of `μ` with no dependent index.  At a
corner, and only at a cell of `μ` that is a corner, nothing but `c` itself is removed
(`YoungDiagram.IsCorner.cells_erase`), and at a cell outside `μ` nothing is removed at all.

## Main definitions

* `YoungDiagram.IsCorner`: the predicate cutting out the corners of a diagram.
* `YoungDiagram.corners`: the corners of a diagram, as a `Finset`.
* `YoungDiagram.erase`: the diagram with the principal upper set of a cell removed.
* `YoungDiagram.cornersEquivPartition`: for a diagram with `n + 1` cells, erasing a corner is
  a bijection from its corners to the partitions of `n` whose diagrams it contains.

## Main results

* `YoungDiagram.IsCorner.cells_erase`: erasing a corner deletes exactly that cell, and
  `YoungDiagram.IsCorner.card_erase`: it drops the number of cells by one.
* `YoungDiagram.exists_isCorner`: a nonempty Young diagram has a corner, so the corner
  recursions are not vacuous.
* `YoungDiagram.exists_isCorner_erase_eq_of_le`: a subdiagram with one cell fewer is the
  erasure of a corner.
* `YoungDiagram.IsCorner.eq_of_fst_eq` and `YoungDiagram.IsCorner.eq_of_rowLen_eq`: the corners of
  a diagram sit in rows of distinct lengths, and `YoungDiagram.IsCorner.fst_lt_colLen_zero`: those
  rows are rows of the diagram.
* `YoungDiagram.isCorner_iff_rowLen`: a cell `(i, j)` is a corner iff `j + 1 = μ.rowLen i` and
  `μ.rowLen (i + 1) < μ.rowLen i`.
* `YoungDiagram.card_corners`: a Young diagram has as many corners as distinct row lengths.
* `YoungDiagram.corners_transpose` and `YoungDiagram.erase_transpose`: corners and
  deletion commute with transposition.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10, where the corner recursion for
  standard Young tableaux is the starting point of the hook-length formula.
-/

public section

namespace YoungDiagram

variable {μ : YoungDiagram} {c d : ℕ × ℕ} {i j : ℕ}

/-! ### Corners -/

/-- A **corner** of a Young diagram: a cell of `μ` with neither the cell to its right nor the cell
below it in `μ`.  These are exactly the maximal cells of `μ`
(`YoungDiagram.IsCorner.eq_of_le`), equivalently the cells whose removal on its own leaves a
set of cells that is still a Young diagram. -/
def IsCorner (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ μ ∧ (c.1, c.2 + 1) ∉ μ ∧ (c.1 + 1, c.2) ∉ μ

/-- The defining conjunction of `YoungDiagram.IsCorner`, for introducing and eliminating the
predicate. -/
theorem isCorner_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    IsCorner μ c ↔ c ∈ μ ∧ (c.1, c.2 + 1) ∉ μ ∧ (c.1 + 1, c.2) ∉ μ :=
  Iff.rfl

instance instDecidableIsCorner (μ : YoungDiagram) (c : ℕ × ℕ) : Decidable (IsCorner μ c) :=
  decidable_of_iff _ (isCorner_def μ c).symm

namespace IsCorner

theorem mem (h : IsCorner μ c) : c ∈ μ := h.1

theorem right_notMem (h : IsCorner μ c) : (c.1, c.2 + 1) ∉ μ := h.2.1

theorem below_notMem (h : IsCorner μ c) : (c.1 + 1, c.2) ∉ μ := h.2.2

/-- A corner is a maximal cell: the only cell of `μ` weakly below and to the right of a corner is
the corner itself. -/
theorem eq_of_le (h : IsCorner μ c) (hd : d ∈ μ) (hcd : c ≤ d) : d = c := by
  obtain ⟨hc1, hc2⟩ := hcd
  have h1 : c.1 = d.1 := by
    refine le_antisymm hc1 (le_of_not_gt fun hlt => h.below_notMem ?_)
    exact μ.up_left_mem hlt hc2 hd
  have h2 : c.2 = d.2 := by
    refine le_antisymm hc2 (le_of_not_gt fun hlt => h.right_notMem ?_)
    exact μ.up_left_mem hc1 hlt hd
  exact Prod.ext h1.symm h2.symm

theorem le_iff (h : IsCorner μ c) (hd : d ∈ μ) : c ≤ d ↔ d = c :=
  ⟨h.eq_of_le hd, fun hdc => hdc ▸ le_rfl⟩

end IsCorner

/-- The corners of a Young diagram, as a finite set of cells. -/
def corners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter (IsCorner μ)

@[simp]
theorem mem_corners : c ∈ corners μ ↔ IsCorner μ c := by
  simp only [corners, Finset.mem_filter, _root_.YoungDiagram.mem_cells, and_iff_right_iff_imp]
  exact fun h => h.mem

theorem corners_subset_cells (μ : YoungDiagram) : corners μ ⊆ μ.cells :=
  Finset.filter_subset _ _

/-- **A nonempty Young diagram has a corner**: a cell maximizing `i + j` has neither the cell to its
right nor the cell below it in the diagram. -/
theorem exists_isCorner (hμ : 0 < μ.card) : ∃ c, IsCorner μ c := by
  obtain ⟨c, hc, hmax⟩ :=
    μ.cells.exists_max_image (fun d => d.1 + d.2) (Finset.card_pos.mp hμ)
  refine ⟨c, hc, fun hmem => ?_, fun hmem => ?_⟩
  · have h := hmax _ hmem
    omega
  · have h := hmax _ hmem
    omega

theorem corners_nonempty (hμ : 0 < μ.card) : (corners μ).Nonempty := by
  obtain ⟨c, hc⟩ := exists_isCorner hμ
  exact ⟨c, mem_corners.mpr hc⟩

/-! ### Deleting a corner -/

/-- The Young diagram obtained from `μ` by deleting the cell `c` together with every cell weakly
below and to the right of it.

The definition is total, so that it can be summed over the corners of `μ` without a dependent index.
It is `Finset.erase` on cells exactly at a corner (`YoungDiagram.IsCorner.cells_erase`), and
it leaves `μ` unchanged at a cell outside `μ`
(`YoungDiagram.erase_eq_self_of_notMem`); at a cell of `μ` that is not a corner it deletes
the entire principal upper set of `c` in `μ`, which is the price of totality. -/
def erase (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram where
  cells := μ.cells.filter fun d => ¬ c ≤ d
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨μ.isLowerSet hba (Finset.mem_coe.mpr ha.1), fun hc => ha.2 (hc.trans hba)⟩

@[simp]
theorem mem_erase : d ∈ erase μ c ↔ d ∈ μ ∧ ¬ c ≤ d :=
  Finset.mem_filter

theorem mem_of_mem_erase (h : d ∈ erase μ c) : d ∈ μ :=
  (mem_erase.mp h).1

/-- A cell is never in the diagram obtained by erasing it. -/
theorem notMem_erase : c ∉ erase μ c := fun hc => (mem_erase.mp hc).2 le_rfl

theorem erase_le (μ : YoungDiagram) (c : ℕ × ℕ) : erase μ c ≤ μ :=
  Finset.filter_subset _ _

/-- Erasing a cell outside a smaller diagram `ν ≤ μ` keeps `ν` inside: a cell of `ν` weakly after
`c` would put `c` in the lower set `ν`. -/
theorem le_erase_of_notMem {ν : YoungDiagram} (hνμ : ν ≤ μ) (hc : c ∉ ν) : ν ≤ erase μ c :=
  fun _ hd => mem_erase.mpr ⟨hνμ hd, fun hcd => hc (ν.isLowerSet hcd hd)⟩

/-- A skew cell of `(μ - c) / ν` is a skew cell of `μ / ν`. -/
theorem mem_sdiff_of_mem_erase_sdiff {ν : YoungDiagram} (hd : d ∈ (erase μ c).cells \ ν.cells) :
    d ∈ μ.cells \ ν.cells :=
  Finset.mem_sdiff.mpr ⟨mem_of_mem_erase (Finset.mem_sdiff.mp hd).1, (Finset.mem_sdiff.mp hd).2⟩

@[simp]
theorem erase_eq_self_of_notMem (h : c ∉ μ) : erase μ c = μ := by
  ext d
  refine ⟨fun hd => mem_of_mem_erase hd, fun hd => mem_erase.mpr ⟨hd, fun hcd => h ?_⟩⟩
  exact μ.isLowerSet hcd hd

/-- Erasing a cell `c` of `μ` gives a diagram that no other cell erases to. -/
theorem erase_inj (hc : c ∈ μ) : erase μ c = erase μ d ↔ c = d := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ rfl⟩
  by_cases hd : d ∈ μ
  swap
  · rw [erase_eq_self_of_notMem hd] at h
    exact notMem_erase (μ := μ) (c := c) (h.symm ▸ hc)
  by_cases hdc : d ≤ c
  · have hcd : ¬ c ≤ d := fun hcd => hne (le_antisymm hcd hdc)
    exact notMem_erase (μ := μ) (c := d) (h ▸ mem_erase.mpr ⟨hd, hcd⟩)
  · exact notMem_erase (μ := μ) (c := c) (h ▸ mem_erase.mpr ⟨hc, hdc⟩)

namespace IsCorner

theorem mem_erase_iff (h : IsCorner μ c) : d ∈ erase μ c ↔ d ∈ μ ∧ d ≠ c := by
  rw [YoungDiagram.mem_erase]
  exact and_congr_right fun hd => not_congr (h.le_iff hd)

@[simp]
theorem cells_erase (h : IsCorner μ c) : (erase μ c).cells = μ.cells.erase c := by
  ext d
  simp only [Finset.mem_erase, _root_.YoungDiagram.mem_cells, h.mem_erase_iff]
  tauto

/-- Erasing a corner drops the number of cells by exactly one. -/
@[simp]
theorem card_erase (h : IsCorner μ c) : (erase μ c).card + 1 = μ.card := by
  rw [YoungDiagram.card, h.cells_erase, Finset.card_erase_of_mem h.mem]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨c, h.mem⟩)

/-- Erasing a corner of a diagram with `n + 1` cells leaves `n` cells. -/
theorem card_erase_eq {n : ℕ} (h : IsCorner μ c) (hμ : μ.card = n + 1) :
    (erase μ c).card = n :=
  Nat.add_right_cancel (h.card_erase.trans hμ)

theorem card_pos (h : IsCorner μ c) : 0 < μ.card :=
  Finset.card_pos.mpr ⟨c, h.mem⟩

/-- A skew cell of `μ / ν` other than the corner `c` is a skew cell of `(μ - c) / ν`. -/
theorem mem_erase_sdiff (h : IsCorner μ c) {ν : YoungDiagram} (hd : d ∈ μ.cells \ ν.cells)
    (hdc : d ≠ c) : d ∈ (erase μ c).cells \ ν.cells :=
  Finset.mem_sdiff.mpr ⟨h.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp hd).1, hdc⟩,
    (Finset.mem_sdiff.mp hd).2⟩

/-- Erasing a corner `c` of `μ` with `ν ≤ μ - c` removes one skew cell of `μ / ν`. -/
theorem card_sub_card_eq_card_erase_sub_card_add_one (h : IsCorner μ c) {ν : YoungDiagram}
    (hle : ν ≤ erase μ c) :
    μ.card - ν.card = (erase μ c).card - ν.card + 1 := by
  have := h.card_erase
  have : ν.card ≤ (erase μ c).card :=
    Finset.card_le_card (_root_.YoungDiagram.cells_subset_iff.mpr hle)
  omega

/-! ### Rows and columns after erasure -/

/-- The cells left after removing a corner are the original cells other than that corner. -/
def eraseCellsEquiv (hc : μ.IsCorner c) :
    ↥(μ.erase c).cells ≃ {d : ↥μ.cells // d ≠ ⟨c, hc.mem⟩} where
  toFun d := ⟨⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩,
    fun h => (hc.mem_erase_iff.mp d.property).2 (congrArg Subtype.val h)⟩
  invFun d := ⟨d.val.val, hc.mem_erase_iff.mpr
    ⟨d.val.property, fun h => d.property (Subtype.ext h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The corner-deletion equivalence preserves the coordinates of every remaining cell. -/
@[simp]
theorem eraseCellsEquiv_apply_coe (hc : μ.IsCorner c) (d : ↥(μ.erase c).cells) :
    ((hc.eraseCellsEquiv d).val : ℕ × ℕ) = d.val :=
  (rfl)

/-- The inverse corner-deletion equivalence preserves cell coordinates. -/
@[simp]
theorem eraseCellsEquiv_symm_apply_coe (hc : μ.IsCorner c)
    (d : {d : ↥μ.cells // d ≠ ⟨c, hc.mem⟩}) :
    ((hc.eraseCellsEquiv).symm d : ℕ × ℕ) = d.val.val :=
  (rfl)

/-- Erasing a corner erases that cell from every row finset. Only its own row contains it. -/
@[simp]
theorem row_erase (h : IsCorner μ c) : (erase μ c).row i = (μ.row i).erase c := by
  ext d
  simp only [mem_row_iff, h.mem_erase_iff, Finset.mem_erase]
  tauto

/-- Erasing a corner erases that cell from every column finset. Only its own column contains it. -/
@[simp]
theorem col_erase (h : IsCorner μ c) : (erase μ c).col j = (μ.col j).erase c := by
  ext d
  simp only [mem_col_iff, h.mem_erase_iff, Finset.mem_erase]
  tauto

/-- Erasing a corner shortens its row by one and leaves every other row unchanged. -/
@[simp]
theorem rowLen_erase (h : IsCorner μ c) :
    (erase μ c).rowLen i = if c.1 = i then μ.rowLen i - 1 else μ.rowLen i := by
  rw [(erase μ c).rowLen_eq_card, h.row_erase, Finset.card_erase_eq_ite,
    μ.rowLen_eq_card]
  simp only [mem_row_iff, h.mem, true_and]

/-- Erasing a corner shortens its column by one and leaves every other column unchanged. -/
@[simp]
theorem colLen_erase (h : IsCorner μ c) :
    (erase μ c).colLen j = if c.2 = j then μ.colLen j - 1 else μ.colLen j := by
  rw [(erase μ c).colLen_eq_card, h.col_erase, Finset.card_erase_eq_ite,
    μ.colLen_eq_card]
  simp only [mem_col_iff, h.mem, true_and]

/-- A corner is the final cell of its row. -/
theorem rowLen_eq_snd_add_one (h : IsCorner μ c) : μ.rowLen c.1 = c.2 + 1 := by
  have hmem := _root_.YoungDiagram.mem_iff_lt_rowLen.mp h.mem
  have hright := h.right_notMem
  rw [_root_.YoungDiagram.mem_iff_lt_rowLen] at hright
  omega

/-- A corner is the final cell of its column. -/
theorem colLen_eq_fst_add_one (h : IsCorner μ c) : μ.colLen c.2 = c.1 + 1 := by
  have hmem := _root_.YoungDiagram.mem_iff_lt_colLen.mp h.mem
  have hbelow := h.below_notMem
  rw [_root_.YoungDiagram.mem_iff_lt_colLen] at hbelow
  omega

/-- A corner is the final cell of its row, so it is determined by the row it lies in: the corners
of a diagram sit in distinct rows. -/
theorem eq_of_fst_eq (hc : IsCorner μ c) (hd : IsCorner μ d) (h : c.1 = d.1) : c = d := by
  have hcr := hc.rowLen_eq_snd_add_one
  have hdr := hd.rowLen_eq_snd_add_one
  rw [h] at hcr
  exact Prod.ext h (by omega)

/-- Distinct corners of a diagram lie in rows of distinct lengths. -/
theorem eq_of_rowLen_eq (hc : IsCorner μ c) (hd : IsCorner μ d)
    (h : μ.rowLen c.1 = μ.rowLen d.1) : c = d := by
  have h2 : c.2 = d.2 := Nat.succ_injective <|
    hc.rowLen_eq_snd_add_one.symm.trans (h.trans hd.rowLen_eq_snd_add_one)
  have h1 : c.1 = d.1 := Nat.succ_injective <|
    hc.colLen_eq_fst_add_one.symm.trans ((congrArg μ.colLen h2).trans hd.colLen_eq_fst_add_one)
  exact hc.eq_of_fst_eq hd h1

/-- The row of a corner is one of the rows of the diagram. -/
theorem fst_lt_colLen_zero (h : IsCorner μ c) : c.1 < μ.colLen 0 :=
  _root_.YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c.2) h.mem)

end IsCorner

/-- **Corners by row lengths.** A cell `c` is a corner of `μ` iff `c.2 + 1 = μ.rowLen c.1` and
`μ.rowLen (c.1 + 1) < μ.rowLen c.1`. -/
theorem isCorner_iff_rowLen :
    IsCorner μ c ↔ c.2 + 1 = μ.rowLen c.1 ∧ μ.rowLen (c.1 + 1) < μ.rowLen c.1 := by
  refine ⟨fun h ↦ ⟨h.rowLen_eq_snd_add_one.symm, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [h.rowLen_eq_snd_add_one]
    exact Nat.lt_succ_of_le (not_lt.mp (mt mem_iff_lt_rowLen.mpr h.below_notMem))
  · refine ⟨mem_iff_lt_rowLen.mpr (h1 ▸ Nat.lt_succ_self c.2),
      fun h ↦ (h1 ▸ mem_iff_lt_rowLen.mp h).false,
      fun h ↦ (Nat.lt_of_lt_of_le (mem_iff_lt_rowLen.mp h)
        (Nat.lt_add_one_iff.mp (h1 ▸ h2))).false⟩

/-- A Young diagram has as many corners as it has distinct row lengths. -/
theorem card_corners (μ : YoungDiagram) :
    μ.corners.card = μ.rowLens.toFinset.card := by
  refine Finset.card_nbij (fun c ↦ μ.rowLen c.1) (fun c hc ↦ ?_) (fun a ha b hb heq ↦ ?_)
    (fun d hd ↦ ?_)
  · have hcor := mem_corners.mp (Finset.mem_coe.mp hc)
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (rowLen_mem_rowLens_iff.mpr (hcor.rowLen_eq_snd_add_one ▸ Nat.succ_pos _)))
  · exact (mem_corners.mp (Finset.mem_coe.mp ha)).eq_of_rowLen_eq
      (mem_corners.mp (Finset.mem_coe.mp hb)) heq
  · obtain ⟨hpos, i₀, hi₀⟩ := mem_rowLens.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hd))
    have hne : ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = d).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rowLen_pos_iff.mp (hi₀ ▸ hpos)), hi₀⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id hne
    have hrow : μ.rowLen i = d := (Finset.mem_filter.mp hi).2
    have hnext : μ.rowLen (i + 1) < d := by
      refine lt_of_le_of_ne (hrow ▸ μ.rowLen_anti i (i + 1) (Nat.le_succ i)) fun heq ↦ ?_
      have hle' : i + 1 ≤ i := hmax (i + 1) <| Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (rowLen_pos_iff.mp (heq ▸ hpos)), heq⟩
      omega
    refine ⟨(i, d - 1), Finset.mem_coe.mpr (mem_corners.mpr (isCorner_iff_rowLen.mpr ?_)), hrow⟩
    exact ⟨(Nat.sub_add_cancel hpos).trans hrow.symm, hrow.symm ▸ hnext⟩

/-- A Young diagram contained in `μ` with exactly one cell fewer is obtained from `μ` by erasing
a corner: the one cell of `μ` it misses. -/
theorem exists_isCorner_erase_eq_of_le {ν : YoungDiagram} (hνμ : ν ≤ μ)
    (hcard : ν.card + 1 = μ.card) : ∃ c, IsCorner μ c ∧ erase μ c = ν := by
  obtain ⟨c, hc⟩ : ∃ c, μ.cells \ ν.cells = {c} := by
    rw [← Finset.card_eq_one, card_cells_sdiff hνμ]
    omega
  have hcμ : c ∈ μ := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
  have hcν : c ∉ ν := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
  -- Every cell of `μ` outside `ν` is `c`.
  have hmem (d : ℕ × ℕ) (hd : d ∈ μ) (hdν : d ∉ ν) : d = c :=
    Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hd, hdν⟩)
  -- A cell of `μ` weakly after `c` lies outside `ν`, so it is `c`.
  have hafter (d : ℕ × ℕ) (hd : d ∈ μ) (hcd : c ≤ d) : d = c :=
    hmem d hd fun hdν ↦ hcν (ν.isLowerSet hcd hdν)
  have hcorner : IsCorner μ c :=
    ⟨hcμ, fun h ↦ by simpa [Prod.ext_iff] using hafter _ h (Prod.mk_le_mk.mpr ⟨le_rfl, by simp⟩),
      fun h ↦ by simpa [Prod.ext_iff] using hafter _ h (Prod.mk_le_mk.mpr ⟨by simp, le_rfl⟩)⟩
  refine ⟨c, hcorner, ?_⟩
  ext d
  rw [mem_cells, mem_cells, hcorner.mem_erase_iff]
  exact ⟨fun ⟨hd, hdc⟩ ↦ by_contra fun hdν ↦ hdc (hmem d hd hdν),
    fun hd ↦ ⟨hνμ hd, fun hdc ↦ hcν (hdc ▸ hd)⟩⟩

/-- For a Young diagram `μ` with `n + 1` cells, erasing a corner is a bijection from the corners
of `μ` to the partitions of `n` whose Young diagrams are contained in `μ`. -/
noncomputable def cornersEquivPartition {n : ℕ} (h : μ.card = n + 1) :
    {c : ℕ × ℕ // c ∈ μ.corners} ≃ {ν : n.Partition // ofPartition ν ≤ μ} :=
  Equiv.ofBijective
    (fun c ↦ ⟨(μ.erase c.val).toPartition
      ((mem_corners.mp c.property).card_erase_eq h), by
        rw [ofPartition_toPartition]
        exact erase_le μ c.val⟩)
    ⟨fun c d hcd ↦ Subtype.ext <| (erase_inj (mem_corners.mp c.property).mem).mp <| by
        rw [← ofPartition_toPartition
            ((mem_corners.mp c.property).card_erase_eq h),
          ← ofPartition_toPartition
            ((mem_corners.mp d.property).card_erase_eq h)]
        exact congrArg (fun ν ↦ ofPartition ν.val) hcd,
      fun ν ↦ by
        obtain ⟨c, hc, hce⟩ := exists_isCorner_erase_eq_of_le ν.property
          (by rw [card_ofPartition, h])
        refine ⟨⟨c, mem_corners.mpr hc⟩, Subtype.ext ?_⟩
        simp only [hce, toPartition_ofPartition]⟩

/-- The partition attached to a corner by `YoungDiagram.cornersEquivPartition` is the shape left
by erasing that corner. -/
@[simp]
theorem ofPartition_cornersEquivPartition_apply {n : ℕ} (h : μ.card = n + 1)
    (c : {c : ℕ × ℕ // c ∈ μ.corners}) :
    ofPartition (cornersEquivPartition h c).val = μ.erase c.val :=
  ofPartition_toPartition ((mem_corners.mp c.property).card_erase_eq h)

/-- Erasing the corner attached to a partition by the inverse of
`YoungDiagram.cornersEquivPartition` leaves the diagram of that partition. -/
@[simp]
theorem erase_cornersEquivPartition_symm_apply {n : ℕ} (h : μ.card = n + 1)
    (ν : {ν : n.Partition // ofPartition ν ≤ μ}) :
    μ.erase ((cornersEquivPartition h).symm ν).val = ofPartition ν.val := by
  rw [← ofPartition_cornersEquivPartition_apply h, Equiv.apply_symm_apply]

/-! ### Transposition -/

@[simp]
theorem isCorner_transpose : IsCorner μ.transpose c ↔ IsCorner μ c.swap := by
  simp only [isCorner_def, _root_.YoungDiagram.mem_transpose, Prod.swap_prod_mk, Prod.fst_swap,
    Prod.snd_swap]
  tauto

@[simp]
theorem corners_transpose (μ : YoungDiagram) :
    corners μ.transpose = (corners μ).image Prod.swap := by
  ext ⟨i, j⟩
  simp [corners, isCorner_transpose]

@[simp]
theorem erase_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    erase μ.transpose c = (erase μ c.swap).transpose := by
  refine SetLike.ext fun d => ?_
  rw [mem_erase, _root_.YoungDiagram.mem_transpose, _root_.YoungDiagram.mem_transpose, mem_erase]
  exact and_congr_right fun _ =>
    not_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end YoungDiagram
