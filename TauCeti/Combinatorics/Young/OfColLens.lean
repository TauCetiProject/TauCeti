/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.Rect.Partitions
import TauCeti.Algebra.Order.BigOperators.Sum.Min

/-!
# The Young diagram of a family of column lengths

A finite family `h : ι → ℕ` gives the Young diagram `ofColLens h` with one column of length `h l`
for each `l`: its row `s` has length the number of `l` with `s < h l`. For an antitone family on
`Fin D` the column `j` has length `h j`. If all the lengths lie strictly between `0` and `N`, the
diagram of the complementary lengths `N - h l` has the same number of columns, and its columns,
read backwards, complement those of `ofColLens h` in `N`: this is the dual diagram of the duality
of Weyl modules.

## Main definitions

* `YoungDiagram.ofColLens`: the diagram with one column of length `h l` for each `l`.

## Main results

* `YoungDiagram.rowLen_ofColLens`, `YoungDiagram.mem_ofColLens`, `YoungDiagram.card_ofColLens`:
  the rows, the cells and the size.
* `YoungDiagram.colLen_ofColLens_of_antitone`: an antitone family on `Fin D` gives the columns.
* `YoungDiagram.colLen_zero_ofColLens_le`: lengths at most `N` give at most `N` rows.
* `YoungDiagram.ofColLens_compl_eq_rectComplement`: the diagram of the complementary lengths is
  the rotated complement in a rectangle.
* `YoungDiagram.rowLen_zero_ofColLens_compl`, `YoungDiagram.colLen_ofColLens_compl_rev_add_colLen`:
  the complementary diagram has the same number of columns, with complementary column lengths.

## Provenance

Adapted from `New.Data.revWeightDegree` and the complementary weights `h ↦ κ τ (N - h)` of
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords` in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
diagrams are written as functions of the column lengths inline; here they are one definition with
its row, cell, size and column lemmas.
-/

public section

namespace YoungDiagram

open Finset

variable {ι : Type*} [Fintype ι] (h : ι → ℕ)

/-- The Young diagram with one column of length `h l` for each `l`: its row `s` has length the
number of `l` with `s < h l`. -/
noncomputable def ofColLens : _root_.YoungDiagram :=
  ofRowLensFin (n := univ.sup h) (fun s ↦ #{l | (s : ℕ) < h l}) fun _ _ hst ↦
    card_le_card fun l ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hst)

variable {h}

/-- The row `s` of `ofColLens h` has length the number of `l` with `s < h l`. -/
@[simp]
theorem rowLen_ofColLens (s : ℕ) : (ofColLens h).rowLen s = #{l | s < h l} :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (n := univ.sup h) (g := fun s ↦ #{l | s < h l}) _
    (fun _ hs ↦ card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ ↦ by
      have := le_sup (f := h) (mem_univ l)
      omega)) s

/-- The cells of `ofColLens h`: `(s, j)` is a cell if and only if `j` is smaller than the number
of `l` with `s < h l`. -/
theorem mem_ofColLens {s j : ℕ} : (s, j) ∈ ofColLens h ↔ j < #{l | s < h l} := by
  rw [mem_iff_lt_rowLen, rowLen_ofColLens]

/-- `ofColLens h` has at most `N` rows if every length is at most `N`. -/
theorem colLen_zero_ofColLens_le {N : ℕ} (hN : ∀ l, h l ≤ N) : (ofColLens h).colLen 0 ≤ N :=
  (colLen_zero_ofRowLensFin_le _ _).trans (Finset.sup_le fun l _ ↦ hN l)

/-- `ofColLens h` has `∑ l, h l` cells. -/
@[simp]
theorem card_ofColLens : (ofColLens h).card = ∑ l, h l := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_ofColLens_le fun l ↦ le_sup (f := h) (mem_univ l))]
  simp only [rowLen_ofColLens]
  rw [← sum_min_eq_sum_range_card_filter_lt]
  exact sum_congr rfl fun l _ ↦ min_eq_right (le_sup (f := h) (mem_univ l))

/-- **The columns of `ofColLens h`**: for an antitone family `h` on `Fin D`, the column `j` has
length `h j`. -/
theorem colLen_ofColLens_of_antitone {D : ℕ} {h : Fin D → ℕ} (hh : Antitone h) (j : Fin D) :
    (ofColLens h).colLen j = h j := by
  refine eq_of_forall_lt_iff fun s ↦ ?_
  rw [← mem_iff_lt_colLen, mem_ofColLens]
  constructor
  · -- If `h j ≤ s`, every `l` with `s < h l` comes before `j`.
    intro hj
    by_contra hs
    have hsub : ({l | s < h l} : Finset (Fin D)) ⊆ Iio j := fun l hl ↦ by
      simp only [mem_filter, mem_univ, true_and] at hl
      exact mem_Iio.2 (lt_of_not_ge fun hjl ↦ hs (hl.trans_le (hh hjl)))
    have := (card_le_card hsub).trans_eq (Fin.card_Iio j)
    omega
  · -- If `s < h j`, every `l ≤ j` has `s < h l`.
    intro hs
    have hsub : Iic j ⊆ ({l | s < h l} : Finset (Fin D)) := fun l hl ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact hs.trans_le (hh (mem_Iic.1 hl))
    have := (Fin.card_Iic j).symm.trans_le (card_le_card hsub)
    omega

variable {N : ℕ}

/-- For lengths strictly between `0` and `N`, the diagram of the complementary lengths `N - h l`
has as many columns as `ofColLens h`. -/
theorem rowLen_zero_ofColLens_compl (hpos : ∀ l, 0 < h l) (hlt : ∀ l, h l < N) :
    (ofColLens fun l ↦ N - h l).rowLen 0 = (ofColLens h).rowLen 0 := by
  simp only [rowLen_ofColLens]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  have := hpos l
  have := hlt l
  omega

/-- For lengths at most `N`, `ofColLens h` fits in the rectangle with `N` rows and one column for
each `l`. -/
theorem ofColLens_le_rect (hN : ∀ l, h l ≤ N) : ofColLens h ≤ rect N (Fintype.card ι) :=
  le_rect_iff.mpr ⟨colLen_zero_ofColLens_le hN,
    (rowLen_ofColLens 0).trans_le ((card_filter_le _ _).trans_eq card_univ)⟩

/-- **The complementary diagram is the rotated complement**: for lengths at most `N`, the diagram
of the lengths `N - h l` is the half-turned complement of `ofColLens h` in the rectangle with `N`
rows and one column for each `l`. -/
theorem ofColLens_compl_eq_rectComplement (hN : ∀ l, h l ≤ N) :
    ofColLens (fun l ↦ N - h l) = (rectComplement ⟨ofColLens h, ofColLens_le_rect hN⟩).val := by
  refine rowLen_injective (funext fun s ↦ ?_)
  by_cases hs : s < N
  · have h1 := rowLen_rectComplement ⟨ofColLens h, ofColLens_le_rect hN⟩ ⟨s, hs⟩
    simp only [Fin.val_rev] at h1
    rw [h1, rowLen_ofColLens, rowLen_ofColLens, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) (fun l ↦ N - (s + 1) < h l),
      Nat.add_sub_cancel_left]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and]
    have := hN l
    omega
  · rw [rowLen_eq_zero_iff.2 ((colLen_zero_ofColLens_le fun l ↦ Nat.sub_le N (h l)).trans
        (not_lt.1 hs)),
      rowLen_eq_zero_iff.2 ((le_rect_iff.mp (rectComplement _).property).1.trans (not_lt.1 hs))]

/-- **The columns of the complementary diagram**: for lengths strictly between `0` and `N`, the
columns of the diagram of the lengths `N - h l`, read backwards, complement those of `ofColLens h`
in `N`. -/
theorem colLen_ofColLens_compl_rev_add_colLen (hpos : ∀ l, 0 < h l) (hlt : ∀ l, h l < N)
    (j : Fin ((ofColLens h).rowLen 0)) :
    (ofColLens fun l ↦ N - h l).colLen (j.rev.cast (rowLen_zero_ofColLens_compl hpos hlt).symm) +
      (ofColLens h).colLen j = N := by
  have hD : (ofColLens h).rowLen 0 = Fintype.card ι := by
    rw [rowLen_ofColLens, filter_true_of_mem fun l _ ↦ hpos l, card_univ]
  have h1 := colLen_rectComplement_rev_add_colLen
    ⟨ofColLens h, ofColLens_le_rect fun l ↦ (hlt l).le⟩ (j.cast hD)
  rw [← ofColLens_compl_eq_rectComplement fun l ↦ (hlt l).le] at h1
  simpa [Fin.val_rev, hD] using h1

end YoungDiagram
