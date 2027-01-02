/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Finite
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

/-!
# Reading order, the superstandard tableaux, and the shapes with a unique standard tableau

Numbering the cells of a Young diagram `μ` in *reading order* -- left to right along the first
row, then left to right along the second, and so on -- labels the cell `(i, j)` by
`YoungDiagram.readingIndex μ (i, j) = μ.rowLen 0 + ⋯ + μ.rowLen (i - 1) + j`.  Reading
order increases along rows and down columns, so this labelling is a standard Young tableau, the
**row-superstandard tableau** `TauCeti.StandardYoungTableau.rowSuperstandard μ`; in particular
`TauCeti.standardCount μ`, the number `f^μ` of standard Young tableaux, is never zero.

Numbering the cells column by column instead gives a second standard Young tableau
`TauCeti.StandardYoungTableau.colSuperstandard μ`, the transpose of the row-superstandard tableau
of the transposed diagram.  The two disagree as soon as `μ` has a cell outside its first row *and*
a cell outside its first column, while a diagram with at most one row, or with at most one column
-- the empty diagram included -- has only one standard Young tableau at all.  So `f^μ = 1` holds
exactly for the diagrams with at most one row and those with at most one column.

## Main definitions

* `YoungDiagram.readingIndex`: the position of a cell in reading order.
* `TauCeti.StandardYoungTableau.rowSuperstandard`: the tableau numbering the cells row by row.
* `TauCeti.StandardYoungTableau.colSuperstandard`: the tableau numbering the cells column by
  column.

## Main results

* `TauCeti.standardCount_pos`: every Young diagram has a standard Young tableau.
* `TauCeti.standardCount_eq_one_iff`: a Young diagram has exactly one standard Young tableau
  precisely when it has at most one row or at most one column, the empty diagram included.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
-/

public section

open scoped Nat

namespace YoungDiagram

variable {μ : YoungDiagram}

/-- The position of the coordinate pair `c` in reading order: the number of cells of `μ` lying in
rows above `c.1`, plus the column index `c.2`.  This is defined for an arbitrary pair, but it
numbers `μ` in reading order only on the cells of `μ`. -/
def readingIndex (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (∑ i ∈ Finset.range c.1, μ.rowLen i) + c.2

/-- The reading index of a coordinate pair is the sum of the lengths of the rows of `μ` above it,
plus its column index. -/
theorem readingIndex_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    readingIndex μ c = (∑ i ∈ Finset.range c.1, μ.rowLen i) + c.2 := by
  rw [readingIndex]

/-- In row `0` the reading index is the column index; for a cell of the first row of `μ` this says
that it is numbered by its column index. -/
@[simp]
theorem readingIndex_zero (μ : YoungDiagram) (j : ℕ) : readingIndex μ (0, j) = j := by
  simp [readingIndex]

/-- The reading index of `(1, 0)` is the length of the first row of `μ`; when `μ` has a second row,
`(1, 0)` is its first cell. -/
@[simp]
theorem readingIndex_one_zero (μ : YoungDiagram) : readingIndex μ (1, 0) = μ.rowLen 0 := by
  simp [readingIndex]

/-- The first `k` row lengths count the cells in the first `k` rows, so the reading index of a
cell of `μ` is smaller than the number of cells of `μ`. -/
theorem readingIndex_lt_card {c : ℕ × ℕ} (hc : c ∈ μ) : readingIndex μ c < μ.card := by
  have hsucc : ∑ i ∈ Finset.range (c.1 + 1), μ.rowLen i ≤ μ.card := by
    rw [sum_range_rowLen_eq_card_filter_fst]
    exact Finset.card_filter_le _ _
  rw [Finset.sum_range_succ] at hsucc
  have hrow := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [readingIndex]
  omega

/-- Reading order runs down the rows: a cell in an earlier row has the smaller reading index. -/
theorem readingIndex_lt_readingIndex_of_fst_lt {c d : ℕ × ℕ} (hc : c ∈ μ) (h : c.1 < d.1) :
    readingIndex μ c < readingIndex μ d := by
  have hsub : Finset.range (c.1 + 1) ⊆ Finset.range d.1 := by
    rw [Finset.range_subset_range]
    omega
  have hmono : ∑ i ∈ Finset.range (c.1 + 1), μ.rowLen i ≤ ∑ i ∈ Finset.range d.1, μ.rowLen i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_range_succ] at hmono
  have hrow := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [readingIndex, readingIndex]
  omega

/-- Reading order runs along each row: within a row, a cell in an earlier column has the smaller
reading index. -/
theorem readingIndex_lt_readingIndex_of_snd_lt {c d : ℕ × ℕ} (hrow : c.1 = d.1) (h : c.2 < d.2) :
    readingIndex μ c < readingIndex μ d := by
  rw [readingIndex, readingIndex, hrow]
  omega

/-- **Reading order is the lexicographic order of the cells**, by row and then by column. -/
theorem readingIndex_lt_readingIndex_iff {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ) :
    readingIndex μ c < readingIndex μ d ↔ c.1 < d.1 ∨ c.1 = d.1 ∧ c.2 < d.2 := by
  refine ⟨fun h => ?_, fun h => h.elim (readingIndex_lt_readingIndex_of_fst_lt hc)
    fun h => readingIndex_lt_readingIndex_of_snd_lt h.1 h.2⟩
  contrapose! h
  obtain hlt | heq := h.1.lt_or_eq
  · exact (readingIndex_lt_readingIndex_of_fst_lt hd hlt).le
  · obtain hlt | heq' := (h.2 heq.symm).lt_or_eq
    · exact (readingIndex_lt_readingIndex_of_snd_lt heq hlt).le
    · rw [Prod.ext heq heq']

/-- Distinct cells of `μ` have distinct reading indices. -/
theorem eq_of_readingIndex_eq {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : readingIndex μ c = readingIndex μ d) : c = d := by
  have hcd := (readingIndex_lt_readingIndex_iff hc hd).not.mp h.not_lt
  have hdc := (readingIndex_lt_readingIndex_iff hd hc).not.mp h.not_gt
  exact Prod.ext (by omega) (by omega)

end YoungDiagram

namespace TauCeti

namespace StandardYoungTableau

variable {μ : YoungDiagram}

/-- The **row-superstandard tableau** of `μ`: the standard Young tableau numbering the cells of
`μ` in reading order, left to right along the first row, then left to right along the second, and
so on.  Its Young symmetrizer is the one used by `Nat.Partition.youngSymmetrizer` and
`TauCeti.weylModuleOfShape`. -/
noncomputable def rowSuperstandard (μ : YoungDiagram) : StandardYoungTableau μ where
  toTableau :=
    Equiv.ofBijective
      (fun c => ⟨YoungDiagram.readingIndex μ c.val, YoungDiagram.readingIndex_lt_card c.property⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun c d hcd =>
          Subtype.ext (YoungDiagram.eq_of_readingIndex_eq c.property d.property
              (congrArg Fin.val hcd)),
          by simp⟩)
  row_strict' := fun {i j₁ j₂} h _ =>
    Fin.lt_def.mpr (YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt
      (μ := μ) (c := (i, j₁)) (d := (i, j₂)) rfl h)
  col_strict' := fun {i₁ i₂ j} h hcell =>
    Fin.lt_def.mpr (YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
      (c := (i₁, j)) (d := (i₂, j)) (μ.up_left_mem h.le (le_refl j) hcell) h)

/-- The row-superstandard tableau labels a cell by its reading index. -/
@[simp]
theorem rowSuperstandard_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (rowSuperstandard μ c).val = YoungDiagram.readingIndex μ c.val := by
  -- `rowSuperstandard` is not `@[expose]`d, so its body is reached through its equation lemma
  -- rather than by definitional unfolding.
  rw [rowSuperstandard]
  rfl

/-- Row indices in the row-reading tableau are monotone in the labels. -/
theorem monotone_rowIndex_rowSuperstandard :
    Monotone (YoungTableau.rowIndex (rowSuperstandard μ).toTableau) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := (rowSuperstandard μ).surjective a
  obtain ⟨e, rfl⟩ := (rowSuperstandard μ).surjective b
  simp only [← toTableau_apply, YoungTableau.rowIndex_apply]
  by_contra h
  have hlt := YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt e.property (not_le.mp h)
  have hval := Fin.le_def.mp hab
  simp only [rowSuperstandard_apply_val] at hval
  omega

/-- The **column-superstandard tableau** of `μ`: the standard Young tableau numbering the cells of
`μ` top to bottom down the first column, then top to bottom down the second, and so on.  It is the
transpose of the row-superstandard tableau of the transposed diagram. -/
noncomputable def colSuperstandard (μ : YoungDiagram) : StandardYoungTableau μ :=
  (transposeEquiv μ).symm (rowSuperstandard μ.transpose)

/-- The column-superstandard tableau labels a cell by the reading index of the transposed cell in
the transposed diagram. -/
@[simp]
theorem colSuperstandard_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (colSuperstandard μ c).val = YoungDiagram.readingIndex μ.transpose c.val.swap := by
  rw [colSuperstandard, transposeEquiv_symm_apply_val, rowSuperstandard_apply_val]

/-- Transposing the column-superstandard tableau of `μ` gives the row-superstandard tableau of the
transposed diagram: this is the defining property of `colSuperstandard`. -/
@[simp]
theorem transpose_colSuperstandard (μ : YoungDiagram) :
    (colSuperstandard μ).transpose = rowSuperstandard μ.transpose := by
  rw [colSuperstandard, ← transposeEquiv_apply, Equiv.apply_symm_apply]

/-- Column indices in the column-reading tableau are monotone in the labels. -/
theorem monotone_colIndex_colSuperstandard :
    Monotone (YoungTableau.colIndex (colSuperstandard μ).toTableau) := by
  intro a b hab
  have h := monotone_rowIndex_rowSuperstandard (μ := μ.transpose)
    ((Fin.cast_le_cast _).mpr hab :
      Fin.cast (YoungDiagram.card_transpose μ).symm a ≤
        Fin.cast (YoungDiagram.card_transpose μ).symm b)
  simpa only [← transpose_colSuperstandard μ, transpose_toTableau,
    YoungTableau.rowIndex_transpose, Fin.cast_cast, Fin.cast_eq_self] using h

/-- Every Young diagram carries a standard Young tableau. -/
instance instNonempty (μ : YoungDiagram) : Nonempty (StandardYoungTableau μ) :=
  ⟨rowSuperstandard μ⟩

/-! ### Diagrams with a unique standard Young tableau -/

/-- A diagram with at most one row has all of its cells in that row. -/
private theorem fst_eq_zero_of_colLen_le_one (h : μ.colLen 0 ≤ 1) {c : ℕ × ℕ} (hc : c ∈ μ) :
    c.1 = 0 := by
  have h₀ : (c.1, 0) ∈ μ := μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
  have := _root_.YoungDiagram.mem_iff_lt_colLen.mp h₀
  omega

/-- A diagram with at most one row admits only the row-superstandard tableau: a standard Young
tableau on a single row labels the cells in increasing order of column index. -/
theorem eq_rowSuperstandard_of_colLen_le_one (h : μ.colLen 0 ≤ 1) (T : StandardYoungTableau μ) :
    T = rowSuperstandard μ := by
  have hcard : μ.card = μ.rowLen 0 := YoungDiagram.card_eq_rowLen_of_colLen_le_one h
  have hmem : ∀ k : Fin μ.card, ((0, (k : ℕ)) : ℕ × ℕ) ∈ μ := fun k =>
    _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (hcard ▸ k.isLt)
  have hid : (fun k : Fin μ.card => T ⟨(0, (k : ℕ)), hmem k⟩) = id :=
    StrictMono.eq_id fun k l hkl => T.row_strict (Fin.lt_def.mp hkl) (hmem l)
  refine ext fun c => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := c
  have hmemij : ((i, j) : ℕ × ℕ) ∈ μ := hij
  have hi : i = 0 := fst_eq_zero_of_colLen_le_one h hmemij
  subst hi
  have hlt : j < μ.card := hcard ▸ _root_.YoungDiagram.mem_iff_lt_rowLen.mp hmemij
  refine Fin.ext ?_
  rw [rowSuperstandard_apply_val, YoungDiagram.readingIndex_zero]
  exact congrArg Fin.val (congrFun hid ⟨j, hlt⟩)

/-- A diagram with at most one row has at most one standard Young tableau. -/
theorem subsingleton_of_colLen_le_one (h : μ.colLen 0 ≤ 1) :
    Subsingleton (StandardYoungTableau μ) :=
  ⟨fun T U =>
    (eq_rowSuperstandard_of_colLen_le_one h T).trans
      (eq_rowSuperstandard_of_colLen_le_one h U).symm⟩

/-- A diagram with at most one column has at most one standard Young tableau. -/
theorem subsingleton_of_rowLen_le_one (h : μ.rowLen 0 ≤ 1) :
    Subsingleton (StandardYoungTableau μ) :=
  (transposeEquiv μ).subsingleton_congr.mpr (subsingleton_of_colLen_le_one (by simpa using h))

/-- If `μ` has a cell outside its first row and a cell outside its first column, then the
row-superstandard and the column-superstandard tableaux differ: reading by rows labels the cell
`(0, 1)` by `1`, while reading by columns labels it by the length of the first column. -/
theorem rowSuperstandard_ne_colSuperstandard (hrow : 1 < μ.rowLen 0) (hcol : 1 < μ.colLen 0) :
    rowSuperstandard μ ≠ colSuperstandard μ := by
  have hmem : ((0, 1) : ℕ × ℕ) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hrow
  intro heq
  have hval := congrArg Fin.val (DFunLike.congr_fun heq ⟨(0, 1), hmem⟩)
  rw [rowSuperstandard_apply_val, colSuperstandard_apply_val, YoungDiagram.readingIndex_zero,
    Prod.swap_prod_mk, YoungDiagram.readingIndex_one_zero,
    _root_.YoungDiagram.rowLen_transpose] at hval
  omega

/-- The column-superstandard tableau labels the cells of the first column by their rows. -/
theorem colSuperstandard_mk_zero_val {r : ℕ} (hr : (r, 0) ∈ μ) :
    (StandardYoungTableau.colSuperstandard μ ⟨(r, 0), hr⟩ : ℕ) = r := by
  rw [StandardYoungTableau.colSuperstandard_apply_val]
  exact YoungDiagram.readingIndex_zero _ _

/-- The row-superstandard tableau labels the cells of the first row by their columns. -/
theorem rowSuperstandard_zero_mk_val {r : ℕ} (hr : (0, r) ∈ μ) :
    (StandardYoungTableau.rowSuperstandard μ ⟨(0, r), hr⟩ : ℕ) = r := by
  rw [StandardYoungTableau.rowSuperstandard_apply_val]
  exact YoungDiagram.readingIndex_zero _ _

/-- The labels smaller than the length of the first column lie in the first column of the
column-superstandard tableau. -/
theorem colIndex_colSuperstandard_eq_zero (k : Fin μ.card) (hk : (k : ℕ) < μ.colLen 0) :
    YoungTableau.colIndex (StandardYoungTableau.colSuperstandard μ).toTableau k = 0 := by
  have hmem : ((k : ℕ), 0) ∈ μ := _root_.YoungDiagram.mem_iff_lt_colLen.mpr hk
  have hk' : k = StandardYoungTableau.colSuperstandard μ ⟨((k : ℕ), 0), hmem⟩ :=
    Fin.ext (colSuperstandard_mk_zero_val hmem).symm
  rw [hk', ← StandardYoungTableau.toTableau_apply, YoungTableau.colIndex_apply]

/-- The labels smaller than the length of the first row lie in the first row of the
row-superstandard tableau. -/
theorem rowIndex_rowSuperstandard_eq_zero (k : Fin μ.card) (hk : (k : ℕ) < μ.rowLen 0) :
    YoungTableau.rowIndex (StandardYoungTableau.rowSuperstandard μ).toTableau k = 0 := by
  have hmem : (0, (k : ℕ)) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hk
  have hk' : k = StandardYoungTableau.rowSuperstandard μ ⟨(0, (k : ℕ)), hmem⟩ :=
    Fin.ext (rowSuperstandard_zero_mk_val hmem).symm
  rw [hk', ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply]

end StandardYoungTableau

/-! ### Counting standard Young tableaux of extreme shapes -/

/-- **Every Young diagram has a standard Young tableau**, namely the row-superstandard one. -/
theorem standardCount_pos (μ : YoungDiagram) : 0 < standardCount μ := by
  rw [standardCount_def]
  exact Fintype.card_pos

/-- The number of standard Young tableaux of a given shape is never zero. -/
@[simp]
theorem standardCount_ne_zero (μ : YoungDiagram) : standardCount μ ≠ 0 :=
  (standardCount_pos μ).ne'

/-- A Young diagram with at most one row has exactly one standard Young tableau. -/
theorem standardCount_eq_one_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    standardCount μ = 1 := by
  have := StandardYoungTableau.subsingleton_of_colLen_le_one h
  rw [standardCount_def]
  exact Fintype.card_eq_one_iff.mpr
    ⟨StandardYoungTableau.rowSuperstandard μ, fun T => Subsingleton.elim _ _⟩

/-- A Young diagram with at most one column has exactly one standard Young tableau. -/
theorem standardCount_eq_one_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    standardCount μ = 1 := by
  rw [← standardCount_transpose]
  exact standardCount_eq_one_of_colLen_le_one (by simpa using h)

/-- A Young diagram with a cell outside its first row and a cell outside its first column has at
least two standard Young tableaux. -/
theorem one_lt_standardCount {μ : YoungDiagram} (hrow : 1 < μ.rowLen 0) (hcol : 1 < μ.colLen 0) :
    1 < standardCount μ := by
  rw [standardCount_def]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨StandardYoungTableau.rowSuperstandard μ, StandardYoungTableau.colSuperstandard μ,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard hrow hcol⟩

/-- **The shapes with a unique standard Young tableau** are exactly the diagrams with at most one
row and those with at most one column; the empty diagram, which satisfies both hypotheses, is one
of them. -/
@[simp]
theorem standardCount_eq_one_iff {μ : YoungDiagram} :
    standardCount μ = 1 ↔ μ.rowLen 0 ≤ 1 ∨ μ.colLen 0 ≤ 1 := by
  refine ⟨fun h => ?_, fun h =>
    h.elim standardCount_eq_one_of_rowLen_le_one standardCount_eq_one_of_colLen_le_one⟩
  by_contra hcon
  have hrow : 1 < μ.rowLen 0 := by
    by_contra hrow
    exact hcon (Or.inl (by omega))
  have hcol : 1 < μ.colLen 0 := by
    by_contra hcol
    exact hcon (Or.inr (by omega))
  exact absurd h (one_lt_standardCount hrow hcol).ne'

end TauCeti
