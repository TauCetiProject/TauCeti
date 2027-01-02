/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.Tableau
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import TauCeti.Combinatorics.Young.Sublevel

/-!
# The labels of a standard Young tableau, ordered by their cells

A standard Young tableau increases along its rows and down its columns, so the order of two of its
labels is decided by their cells as soon as those cells share a row or a column: two labels in one
column are ordered as their rows are (`TauCeti.StandardYoungTableau.lt_iff_rowIndex_lt`), and two
labels in one row are ordered as their columns are
(`TauCeti.StandardYoungTableau.lt_iff_colIndex_lt`).

More generally, the labelling is strictly monotone for the product order on cells
(`TauCeti.StandardYoungTableau.strictMono_toTableau`). The cells whose labels are below a cutoff
`i` form an initial Young diagram (`TauCeti.StandardYoungTableau.initialDiagram`) of size `i.val`,
and the cell carrying `i` is addable to this diagram. These results support the separation of
standard tableaux by transformed label contents in
`TauCeti/Combinatorics/Young/StandardTableau/Separation.lean`.

A standard Young tableau is also determined by the row of each of its labels
(`TauCeti.StandardYoungTableau.rowIndex_injective`): the labels of a row are placed there in
increasing order, so nothing is left to choose once the rows are known.

In the language of the Specht modules, the injectivity says that distinct standard tableaux have
distinct tabloids, and that is how
`TauCeti/RepresentationTheory/Symmetric/Specht/StandardBasis.lean` uses it.

## Main results

* `TauCeti.StandardYoungTableau.lt_iff_rowIndex_lt`: labels in one column are ordered by row.
* `TauCeti.StandardYoungTableau.lt_iff_colIndex_lt`: labels in one row are ordered by column.
* `TauCeti.StandardYoungTableau.apply_lt_apply_of_le`: more generally, labels increase strictly
  along the product order of the cells; `TauCeti.StandardYoungTableau.apply_lt_apply_of_mem` is
  its form for cells given by their coordinates.
* `TauCeti.StandardYoungTableau.strictMono_toTableau`: the labelling is strictly monotone for the
  product order on cells.
* `TauCeti.StandardYoungTableau.initialDiagram`: the Young diagram filled by labels below a cutoff.
* `TauCeti.StandardYoungTableau.initialDiagram_le`: an initial diagram lies inside the shape.
* `TauCeti.StandardYoungTableau.card_initialDiagram`: the initial diagram at cutoff `i` has `i.val`
  cells.
* `TauCeti.StandardYoungTableau.isAddable_initialDiagram`: the cutoff cell is addable to its initial
  diagram.
* `TauCeti.StandardYoungTableau.labelContent_eq_rowLen_initialDiagram_sub_rowIndex`:
  a label sits at the end of its row of the initial diagram before it.
* `TauCeti.StandardYoungTableau.addCell_initialDiagram` and
  `TauCeti.StandardYoungTableau.rowLen_initialDiagram_of_val_eq_succ`: adding the cell of a label
  to its initial diagram gives the initial diagram of the next label, whose row lengths differ
  only in the row of the label.
* `TauCeti.StandardYoungTableau.addCell_initialDiagram_eq_of_last`: adding the largest-label
  cell to its initial diagram recovers the whole shape.
* `TauCeti.exists_standardYoungTableau_toTableau_eq_iff`: conversely, a tableau whose labels
  increase down each column and along each row is standard.
* `TauCeti.StandardYoungTableau.rowIndex_injective`: a standard Young tableau is determined by the
  rows of its labels.

## References

* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 2.5, where the standard tableaux are
  ordered by their tabloids.
-/

public section

namespace TauCeti

open YoungTableau

namespace StandardYoungTableau

variable {μ : YoungDiagram}

/-- Two standard tableaux of the same shape are equal if the cells of every label except
possibly the largest agree. -/
theorem ext_of_cell_eq_except_last (T U : StandardYoungTableau μ)
    (h : ∀ i : Fin μ.card, i.val + 1 < μ.card →
      (rowIndex T.toTableau i, colIndex T.toTableau i) =
        (rowIndex U.toTableau i, colIndex U.toTableau i)) : T = U := by
  apply toTableau_injective
  apply Equiv.symm_bijective.injective
  have hold (i : Fin μ.card) (hi : i.val + 1 < μ.card) :
      T.toTableau.symm i = U.toTableau.symm i := by
    apply Subtype.ext
    simpa only [rowIndex_def, colIndex_def, Prod.mk.eta] using h i hi
  apply Equiv.ext
  intro i
  by_cases hi : i.val + 1 < μ.card
  · exact hold i hi
  · obtain ⟨j, hj⟩ := U.toTableau.symm.surjective (T.toTableau.symm i)
    by_cases hji : j = i
    · simpa only [hji] using hj.symm
    · have hjlt : j.val + 1 < μ.card := by
        have := j.isLt
        have := i.isLt
        have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        omega
      exact (hji (T.toTableau.symm.injective ((hold j hjlt).trans hj))).elim

/-! ### Comparing two labels in a common row or column -/

/-- Naming a cell by the row and the column of a label recovers that label. -/
private theorem apply_eq_of_coe_eq (T : StandardYoungTableau μ) (x : Fin μ.card) {c : ↥μ.cells}
    (h : (c : ℕ × ℕ) = (rowIndex T.toTableau x, colIndex T.toTableau x)) : T c = x := by
  have hc : c = T.toTableau.symm x := Subtype.ext (by rw [h, rowIndex_def, colIndex_def])
  rw [hc]
  exact T.toTableau.apply_symm_apply x

/-- Of two labels of a standard Young tableau lying in a common column, the one in the earlier row
is the smaller. -/
theorem lt_of_rowIndex_lt (T : StandardYoungTableau μ) {x y : Fin μ.card}
    (hcol : colIndex T.toTableau x = colIndex T.toTableau y)
    (hrow : rowIndex T.toTableau x < rowIndex T.toTableau y) : x < y := by
  have hlt := T.col_strict hrow (rowIndex_colIndex_mem T.toTableau y)
  rwa [apply_eq_of_coe_eq T x (by simp [hcol]), apply_eq_of_coe_eq T y rfl] at hlt

/-- Of two labels of a standard Young tableau lying in a common row, the one in the earlier column
is the smaller. -/
theorem lt_of_colIndex_lt (T : StandardYoungTableau μ) {x y : Fin μ.card}
    (hrow : rowIndex T.toTableau x = rowIndex T.toTableau y)
    (hcol : colIndex T.toTableau x < colIndex T.toTableau y) : x < y := by
  have hlt := T.row_strict hcol (rowIndex_colIndex_mem T.toTableau y)
  rwa [apply_eq_of_coe_eq T x (by simp [hrow]), apply_eq_of_coe_eq T y rfl] at hlt

/-- **Two labels of a standard Young tableau in a common column are ordered as their rows are.** -/
theorem lt_iff_rowIndex_lt (T : StandardYoungTableau μ) {x y : Fin μ.card}
    (hcol : colIndex T.toTableau x = colIndex T.toTableau y) :
    x < y ↔ rowIndex T.toTableau x < rowIndex T.toTableau y := by
  refine ⟨fun hxy => ?_, lt_of_rowIndex_lt T hcol⟩
  rcases lt_trichotomy (rowIndex T.toTableau x) (rowIndex T.toTableau y) with hr | hr | hr
  · exact hr
  · exact absurd (rowIndex_colIndex_injective T.toTableau (Prod.ext hr hcol)) hxy.ne
  · exact absurd (lt_of_rowIndex_lt T hcol.symm hr) (asymm hxy)

/-- **Two labels of a standard Young tableau in a common row are ordered as their columns are.** -/
theorem lt_iff_colIndex_lt (T : StandardYoungTableau μ) {x y : Fin μ.card}
    (hrow : rowIndex T.toTableau x = rowIndex T.toTableau y) :
    x < y ↔ colIndex T.toTableau x < colIndex T.toTableau y := by
  refine ⟨fun hxy => ?_, lt_of_colIndex_lt T hrow⟩
  rcases lt_trichotomy (colIndex T.toTableau x) (colIndex T.toTableau y) with hc | hc | hc
  · exact hc
  · exact absurd (rowIndex_colIndex_injective T.toTableau (Prod.ext hrow hc)) hxy.ne
  · exact absurd (lt_of_colIndex_lt T hrow.symm hc) (asymm hxy)

/-! ### Comparing two labels along the product order of cells -/

/-- The labels of a standard Young tableau increase strictly along the product order of the
cells. -/
theorem apply_lt_apply_of_le (T : StandardYoungTableau μ) {c d : ↥μ.cells} (h₁ : c.val.1 ≤ d.val.1)
    (h₂ : c.val.2 ≤ d.val.2) (hne : c ≠ d) : T c < T d := by
  obtain ⟨⟨i₁, j₁⟩, hc⟩ := c
  obtain ⟨⟨i₂, j₂⟩, hd⟩ := d
  simp only at h₁ h₂
  have hd' : (i₂, j₂) ∈ μ := (YoungDiagram.mem_cells _).mp hd
  have hm : (i₁, j₂) ∈ μ := μ.up_left_mem h₁ le_rfl hd'
  -- pass through the cell `(i₁, j₂)`, first along the row of `c`, then down the column of `d`
  have hrow : T ⟨(i₁, j₁), hc⟩ ≤ T ⟨(i₁, j₂), (YoungDiagram.mem_cells _).mpr hm⟩ := by
    rcases h₂.lt_or_eq with h | rfl
    · exact (T.row_strict h hm).le
    · exact le_rfl
  have hcol : T ⟨(i₁, j₂), (YoungDiagram.mem_cells _).mpr hm⟩ ≤ T ⟨(i₂, j₂), hd⟩ := by
    rcases h₁.lt_or_eq with h | rfl
    · exact (T.col_strict h hd').le
    · exact le_rfl
  refine lt_of_le_of_ne (hrow.trans hcol) fun h => hne ?_
  exact T.injective h

/-- Coordinate form of `TauCeti.StandardYoungTableau.apply_lt_apply_of_le`: the label of the cell
`(i₁, j₁)` is smaller than that of a different cell `(i₂, j₂)` weakly below and to the right of
it. -/
theorem apply_lt_apply_of_mem (T : StandardYoungTableau μ) {i₁ j₁ i₂ j₂ : ℕ}
    (hc : (i₁, j₁) ∈ μ) (hd : (i₂, j₂) ∈ μ) (h₁ : i₁ ≤ i₂) (h₂ : j₁ ≤ j₂)
    (hne : i₁ < i₂ ∨ j₁ < j₂) : T ⟨(i₁, j₁), hc⟩ < T ⟨(i₂, j₂), hd⟩ :=
  T.apply_lt_apply_of_le h₁ h₂ fun h => by
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    omega

/-- The labels of a standard Young tableau are strictly monotone in the product order on cells. -/
theorem strictMono_toTableau (T : StandardYoungTableau μ) : StrictMono T.toTableau :=
  fun _ _ h => T.apply_lt_apply_of_le h.le.1 h.le.2 h.ne

/-- The diagram of the cells labelled strictly below `i` in a standard Young tableau. -/
def initialDiagram (T : StandardYoungTableau μ) (i : Fin μ.card) : YoungDiagram :=
  μ.strictSublevel T.toTableau T.strictMono_toTableau.monotone i

/-- The cells of the initial diagram are exactly those carrying a label below its cutoff. -/
@[simp]
theorem mem_initialDiagram {T : StandardYoungTableau μ} {i : Fin μ.card} {c : ℕ × ℕ} :
    c ∈ T.initialDiagram i ↔
      ∃ j < i, (rowIndex T.toTableau j, colIndex T.toTableau j) = c := by
  rw [initialDiagram, YoungDiagram.mem_strictSublevel]
  constructor
  · rintro ⟨hc, hlt⟩
    exact ⟨T.toTableau ⟨c, hc⟩, hlt, Prod.ext (rowIndex_apply _ _) (colIndex_apply _ _)⟩
  · rintro ⟨j, hj, rfl⟩
    let c : ↥μ.cells :=
      ⟨(rowIndex T.toTableau j, colIndex T.toTableau j), rowIndex_colIndex_mem T.toTableau j⟩
    have h : T c = j := apply_eq_of_coe_eq T j (c := c) rfl
    have hlt : T.toTableau c < i := by rwa [toTableau_apply, h]
    exact ⟨c.property, hlt⟩

/-- A cell lies in the initial diagram exactly when it is a cell of the shape whose label is
below the cutoff. -/
theorem mem_initialDiagram_iff_exists_lt {T : StandardYoungTableau μ} {i : Fin μ.card}
    {c : ℕ × ℕ} : c ∈ T.initialDiagram i ↔ ∃ hc : c ∈ μ, T ⟨c, hc⟩ < i := by
  rw [initialDiagram, YoungDiagram.mem_strictSublevel]
  simp only [YoungDiagram.mem_cells, toTableau_apply]

/-- Every initial diagram of a standard tableau is contained in its final shape. -/
theorem initialDiagram_le (T : StandardYoungTableau μ) (i : Fin μ.card) :
    T.initialDiagram i ≤ μ :=
  fun _ hc => (mem_initialDiagram_iff_exists_lt.mp hc).1

/-- Each label below the cutoff accounts for one cell of the initial diagram. -/
@[simp]
theorem card_initialDiagram (T : StandardYoungTableau μ) (i : Fin μ.card) :
    (T.initialDiagram i).card = i.val := by
  have h : (T.initialDiagram i).cells =
      (Finset.Iio i).image (fun j => (rowIndex T.toTableau j, colIndex T.toTableau j)) := by
    ext c
    simp only [YoungDiagram.mem_cells, mem_initialDiagram, Finset.mem_image, Finset.mem_Iio]
  rw [YoungDiagram.card, h,
    Finset.card_image_of_injective _ (rowIndex_colIndex_injective T.toTableau), Fin.card_Iio]

/-- The cell carrying the cutoff label is addable to the initial diagram. -/
theorem isAddable_initialDiagram (T : StandardYoungTableau μ) (i : Fin μ.card) :
    (T.initialDiagram i).IsAddable (rowIndex T.toTableau i, colIndex T.toTableau i) := by
  rw [YoungDiagram.isAddable_def]
  refine ⟨?_, ?_⟩
  · intro hi
    obtain ⟨j, hj, hji⟩ := mem_initialDiagram.mp hi
    exact hj.ne (rowIndex_colIndex_injective T.toTableau hji)
  · intro c hc
    have hm : c ∈ μ := μ.isLowerSet hc.le (rowIndex_colIndex_mem T.toTableau i)
    rw [rowIndex_def, colIndex_def] at hc
    have hlt := T.apply_lt_apply_of_le (c := ⟨c, hm⟩) (d := T.toTableau.symm i)
      hc.le.1 hc.le.2 (fun h => hc.ne (congrArg Subtype.val h))
    simp only [← toTableau_apply T, Equiv.apply_symm_apply] at hlt
    exact mem_initialDiagram.mpr
      ⟨_, hlt, Prod.ext (rowIndex_apply _ _) (colIndex_apply _ _)⟩

/-- The content of a label is the length of its row in the initial diagram before it, minus the
row: the label sits at the end of that row. -/
theorem labelContent_eq_rowLen_initialDiagram_sub_rowIndex (T : StandardYoungTableau μ)
    (i : Fin μ.card) :
    labelContent T.toTableau i =
      ((T.initialDiagram i).rowLen (rowIndex T.toTableau i) : ℤ) - rowIndex T.toTableau i := by
  have h : colIndex T.toTableau i = (T.initialDiagram i).rowLen (rowIndex T.toTableau i) :=
    (T.isAddable_initialDiagram i).snd_eq_rowLen
  rw [labelContent_eq_colIndex_sub_rowIndex, h]

/-- Adding the cell carrying a label to its initial diagram gives the initial diagram of the
next label. -/
theorem addCell_initialDiagram (T : StandardYoungTableau μ) (i : Fin μ.card)
    (hi : i.val + 1 < μ.card) :
    YoungDiagram.addCell (T.initialDiagram i) (rowIndex T.toTableau i, colIndex T.toTableau i) =
      T.initialDiagram ⟨i.val + 1, hi⟩ := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    (T.isAddable_initialDiagram i).mem_addCell_iff, mem_initialDiagram, mem_initialDiagram]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, Fin.lt_def.mpr (by have := Fin.lt_def.mp hj; simp only at this ⊢; omega), rfl⟩
    · exact ⟨i, Fin.lt_def.mpr (by simp), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Fin.lt_def.mp hj)) with h | h
    · exact Or.inl ⟨j, Fin.lt_def.mpr h, rfl⟩
    · exact Or.inr (by rw [Fin.ext h])

/-- Placing a label lengthens its row of the initial diagram by one: the initial diagram of the
next label agrees with that of `i` except in the row of `i`, which has one more cell. -/
theorem rowLen_initialDiagram_of_val_eq_succ (T : StandardYoungTableau μ)
    {i j : Fin μ.card} (hij : j.val = i.val + 1) (r : ℕ) :
    (T.initialDiagram j).rowLen r =
      (T.initialDiagram i).rowLen r + if rowIndex T.toTableau i = r then 1 else 0 := by
  obtain ⟨j, hj⟩ := j
  simp only at hij
  subst hij
  rw [← T.addCell_initialDiagram i hj, (T.isAddable_initialDiagram i).rowLen_addCell r]
  split_ifs <;> rfl

/-- Adding the cell carrying the largest label to its initial diagram recovers the whole
shape. -/
theorem addCell_initialDiagram_eq_of_last (T : StandardYoungTableau μ) (i : Fin μ.card)
    (hi : i.val + 1 = μ.card) :
    YoungDiagram.addCell (T.initialDiagram i)
      (rowIndex T.toTableau i, colIndex T.toTableau i) = μ := by
  have hc := T.isAddable_initialDiagram i
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le
  · exact YoungDiagram.addCell_le_iff.mpr
      ⟨fun _ hd ↦ (YoungDiagram.mem_strictSublevel.mp hd).1,
        rowIndex_colIndex_mem T.toTableau i⟩
  · simp only [hc.card_addCell, card_initialDiagram, hi, le_refl]

end StandardYoungTableau

/-! ### Recognising a standard Young tableau -/

/-- **A tableau is standard exactly when its labels increase down each column and along each
row**, read on the row and the column of a label rather than on the cells.  This is the converse of
`TauCeti.StandardYoungTableau.lt_of_rowIndex_lt` and
`TauCeti.StandardYoungTableau.lt_of_colIndex_lt`, and it is how a tableau produced by the
straightening algorithm is recognised as standard. -/
theorem exists_standardYoungTableau_toTableau_eq_iff {μ : YoungDiagram} (t : YoungTableau μ) :
    (∃ T : StandardYoungTableau μ, T.toTableau = t) ↔
      ((∀ x y : Fin μ.card, colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y) ∧
        ∀ x y : Fin μ.card, rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨fun _ _ hcol hrow => T.lt_of_rowIndex_lt hcol hrow,
      fun _ _ hrow hcol => T.lt_of_colIndex_lt hrow hcol⟩
  · rintro ⟨hcol, hrow⟩
    refine ⟨⟨t, fun {i j₁ j₂} h hcell => ?_, fun {i₁ i₂ j} h hcell => ?_⟩, rfl⟩
    · exact hrow _ _ (by simp only [rowIndex_apply]) (by simp only [colIndex_apply]; exact h)
    · exact hcol _ _ (by simp only [colIndex_apply]) (by simp only [rowIndex_apply]; exact h)

/-! ### A standard Young tableau is determined by the rows of its labels -/

/-- **A standard Young tableau is determined by the rows of its labels.** -/
theorem StandardYoungTableau.rowIndex_injective (μ : YoungDiagram) :
    Function.Injective fun T : StandardYoungTableau μ => rowIndex T.toTableau := by
  classical
  intro T U h
  have hrow' : rowIndex T.toTableau = rowIndex U.toTableau := h
  obtain ⟨σ, hrel⟩ := exists_relabel_eq T.toTableau U.toTableau
  -- `σ` carries `T` to `U`, so the row and the column that `U` gives to `σ k` are those that `T`
  -- gives to `k`
  have hrowU : ∀ k, rowIndex U.toTableau (σ k) = rowIndex T.toTableau k := by
    intro k
    rw [← hrel, rowIndex_relabel]
    simp
  have hcolU : ∀ k, colIndex U.toTableau (σ k) = colIndex T.toTableau k := by
    intro k
    rw [← hrel, colIndex_relabel]
    simp
  have hrow : ∀ k, rowIndex T.toTableau (σ k) = rowIndex T.toTableau k := fun k => by
    rw [congrFun hrow' (σ k), hrowU k]
  -- on each row of `T` the permutation `σ` is increasing, so it is the identity there
  have hσ : σ = 1 := by
    refine Equiv.ext fun x => ?_
    -- `σ` preserves the row of `x`, so it restricts to a permutation of that row
    have hs : ∀ y, rowIndex T.toTableau (σ y) = rowIndex T.toTableau x ↔
        rowIndex T.toTableau y = rowIndex T.toTableau x := fun y => by rw [hrow y]
    have hmono : StrictMono (σ.subtypePerm hs :
        Equiv.Perm {y // rowIndex T.toTableau y = rowIndex T.toTableau x}) := by
      rintro ⟨y, hy⟩ ⟨y', hy'⟩ hlt
      rw [Equiv.Perm.subtypePerm_apply, Equiv.Perm.subtypePerm_apply, Subtype.mk_lt_mk,
        StandardYoungTableau.lt_iff_colIndex_lt U (by rw [hrowU y, hrowU y', hy, hy']),
        hcolU y, hcolU y', ← StandardYoungTableau.lt_iff_colIndex_lt T (hy.trans hy'.symm)]
      exact hlt
    have hfix : σ x = x := by
      simpa using congrArg Subtype.val (StrictMono.apply_eq (x := ⟨x, rfl⟩) hmono)
    simpa using hfix
  exact StandardYoungTableau.toTableau_injective (by rw [← hrel, hσ, relabel_one])

end TauCeti
