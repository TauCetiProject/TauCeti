/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Diagram
public import Mathlib.Algebra.BigOperators.Intervals
public import TauCeti.Combinatorics.Young.Rect.Partitions
import TauCeti.Algebra.Order.BigOperators.Sum.Min

/-!
# The Young diagram of a family of column heights

A finite family `h : ι → ℕ` of heights at most `N` gives the Young diagram `ofHeights N h` with one
column of height `h l` for each `l`: its row `s` has length the number of `l` with `s < h l`.
If all the heights lie strictly between `0` and `N`, the diagram of the complementary heights
`N - h l` has the same number of columns, and its columns, read backwards, complement those of
`ofHeights N h` in `N`: this is the dual diagram of the duality of Weyl modules.

## Main definitions

* `YoungDiagram.ofHeights`: the diagram with one column of height `h l` for each `l`.

## Main results

* `YoungDiagram.rowLen_ofHeights`, `YoungDiagram.card_ofHeights`: the rows and the size.
* `YoungDiagram.colLen_zero_ofHeights_le_of_le`: heights at most `N` give at most `N` rows.
* `YoungDiagram.ofHeights_compl_eq_rectComplement`: the diagram of the complementary heights is
  the rotated complement in a rectangle.
* `YoungDiagram.rowLen_ofHeights_compl_zero`, `YoungDiagram.colLen_ofHeights_compl_add`: the
  complementary diagram has the same number of columns, with complementary column heights.

## Provenance

Adapted from `New.Data.revWeightDegree` and the complementary weights `h ↦ κ τ (N - h)` of
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords` in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
diagrams are written as functions of the heights inline; here they are one definition with its
row, size and column lemmas.
-/

public section

namespace YoungDiagram

open Finset

variable {ι : Type*} [Fintype ι] (N : ℕ) (h : ι → ℕ)

/-- The Young diagram with one column of height `h l` for each `l`, cut at `N` rows. -/
noncomputable def ofHeights : _root_.YoungDiagram :=
  ofRowLensFin (n := N) (fun s ↦ #{l | (s : ℕ) < h l}) fun _ _ hst ↦ card_le_card fun l ↦ by
    simp only [mem_filter, mem_univ, true_and]
    exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hst)

variable {N h}

/-- The row `s` of `ofHeights N h` has length the number of heights above `s`. -/
theorem rowLen_ofHeights (hh : ∀ l, h l ≤ N) (s : ℕ) :
    (ofHeights N h).rowLen s = #{l | s < h l} :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (n := N) (g := fun s ↦ #{l | s < h l}) _
    (fun _ hs ↦ card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ ↦ by have := hh l; omega)) s

/-- `ofHeights N h` has at most `N` rows. -/
theorem colLen_zero_ofHeights_le : (ofHeights N h).colLen 0 ≤ N :=
  colLen_zero_ofRowLensFin_le _ _

/-- `ofHeights N h` has `∑ l, h l` cells. -/
theorem card_ofHeights (hh : ∀ l, h l ≤ N) : (ofHeights N h).card = ∑ l, h l := by
  rw [card_eq_sum_range_rowLen _ colLen_zero_ofHeights_le]
  simp only [rowLen_ofHeights hh]
  rw [← sum_min_eq_sum_range_card_filter_lt]
  exact sum_congr rfl fun l _ ↦ min_eq_right (hh l)

variable {n : ℕ}

/-- `ofHeights n h` has at most `N` rows if every height is at most `N`. -/
theorem colLen_zero_ofHeights_le_of_le (hN : ∀ l, h l ≤ N) : (ofHeights n h).colLen 0 ≤ N := by
  by_contra hc
  have hNn : N < n := (lt_of_not_ge hc).trans_le colLen_zero_ofHeights_le
  have hm : (N, 0) ∈ ofHeights n h := mem_iff_lt_colLen.2 (by omega)
  -- The row `N < n` is one of the prescribed rows of `ofRowLensFin`.
  have hrow : (ofHeights n h).rowLen N = #{l | N < h l} := rowLen_ofRowLensFin _ _ ⟨N, hNn⟩
  rw [mem_iff_lt_rowLen, hrow] at hm
  obtain ⟨l, hl⟩ := card_pos.1 hm
  simp only [mem_filter, mem_univ, true_and] at hl
  exact absurd (hN l) (not_le.2 hl)

/-- The complementary diagram has as many columns as `ofHeights n h`, all heights being positive
and below `N`. -/
theorem rowLen_ofHeights_compl_zero (hpos : ∀ l, 0 < h l) (hhn : ∀ l, h l ≤ n)
    (hlt : ∀ l, h l < N) :
    (ofHeights N fun l ↦ N - h l).rowLen 0 = (ofHeights n h).rowLen 0 := by
  rw [rowLen_ofHeights hhn, rowLen_ofHeights fun l ↦ Nat.sub_le _ _]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  have := hpos l
  have := hlt l
  omega

/-- `ofHeights n h` fits in the rectangle with `N` rows and one column for each height, if every
height is at most `N`. -/
theorem ofHeights_le_rect (hhn : ∀ l, h l ≤ n) (hN : ∀ l, h l ≤ N) :
    ofHeights n h ≤ rect N (Fintype.card ι) :=
  le_rect_iff.mpr ⟨colLen_zero_ofHeights_le_of_le hN,
    (rowLen_ofHeights hhn 0).trans_le ((card_filter_le _ _).trans_eq card_univ)⟩

/-- **The complementary diagram is the rotated complement**: for heights at most `N`, the diagram
of the heights `N - h l` is the half-turned complement of `ofHeights n h` in the rectangle with
`N` rows and one column for each height. -/
theorem ofHeights_compl_eq_rectComplement (hhn : ∀ l, h l ≤ n) (hN : ∀ l, h l ≤ N) :
    ofHeights N (fun l ↦ N - h l) =
      (rectComplement ⟨ofHeights n h, ofHeights_le_rect hhn hN⟩).val := by
  refine rowLen_injective (funext fun s ↦ ?_)
  by_cases hs : s < N
  · have h1 := rowLen_rectComplement ⟨ofHeights n h, ofHeights_le_rect hhn hN⟩ ⟨s, hs⟩
    simp only [Fin.val_rev] at h1
    rw [h1, rowLen_ofHeights (fun l ↦ Nat.sub_le _ _), rowLen_ofHeights hhn, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) (fun l ↦ N - (s + 1) < h l),
      Nat.add_sub_cancel_left]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and]
    have := hN l
    omega
  · rw [rowLen_eq_zero_iff.2 (colLen_zero_ofHeights_le.trans (not_lt.1 hs)),
      rowLen_eq_zero_iff.2 ((le_rect_iff.mp (rectComplement _).property).1.trans (not_lt.1 hs))]

/-- **The columns of the complementary diagram**, read backwards, complement those of
`ofHeights n h` in `N`. -/
theorem colLen_ofHeights_compl_add (hpos : ∀ l, 0 < h l) (hhn : ∀ l, h l ≤ n)
    (hlt : ∀ l, h l < N) (j : Fin ((ofHeights n h).rowLen 0)) :
    (ofHeights N fun l ↦ N - h l).colLen
        (j.rev.cast (rowLen_ofHeights_compl_zero hpos hhn hlt).symm) +
      (ofHeights n h).colLen j = N := by
  have hD : (ofHeights n h).rowLen 0 = Fintype.card ι := by
    rw [rowLen_ofHeights hhn, filter_true_of_mem fun l _ ↦ hpos l, card_univ]
  have h1 := colLen_rectComplement_rev_add_colLen
    ⟨ofHeights n h, ofHeights_le_rect hhn fun l ↦ (hlt l).le⟩ (j.cast hD)
  rw [← ofHeights_compl_eq_rectComplement hhn fun l ↦ (hlt l).le] at h1
  simpa [Fin.val_rev, hD] using h1

end YoungDiagram
