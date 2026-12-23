/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Diagram
public import Mathlib.Algebra.BigOperators.Intervals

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
* `YoungDiagram.colLen_eq_card_filter`: a column length counted over a range of rows.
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
  simp only [rowLen_ofHeights hh, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← card_filter, show (range N).filter (· < h l) = range (h l) by
    ext s; simp only [mem_filter, mem_range]; have := hh l; omega, card_range]

/-- A column length of a Young diagram with at most `N` rows, counted over the first `N` rows. -/
theorem colLen_eq_card_filter (μ : _root_.YoungDiagram) (hμ : μ.colLen 0 ≤ N) (c : ℕ) :
    μ.colLen c = #{s ∈ range N | c < μ.rowLen s} := by
  have hc := μ.colLen_anti 0 c (Nat.zero_le c)
  rw [show (range N).filter (fun s ↦ c < μ.rowLen s) = range (μ.colLen c) by
    ext s
    simp only [mem_filter, mem_range, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    omega, card_range]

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

/-- **The columns of the complementary diagram**, read backwards, complement those of
`ofHeights n h` in `N`. -/
theorem colLen_ofHeights_compl_add (hpos : ∀ l, 0 < h l) (hhn : ∀ l, h l ≤ n)
    (hlt : ∀ l, h l < N) (j : Fin ((ofHeights n h).rowLen 0)) :
    (ofHeights N fun l ↦ N - h l).colLen
        (j.rev.cast (rowLen_ofHeights_compl_zero hpos hhn hlt).symm) +
      (ofHeights n h).colLen j = N := by
  have hD : (ofHeights n h).rowLen 0 = Fintype.card ι := by
    rw [rowLen_ofHeights hhn, filter_true_of_mem fun l _ ↦ hpos l, card_univ]
  -- The rows of the complementary diagram are the complements of the reflected rows.
  have hrow (s : ℕ) (hs : s < N) : (ofHeights N fun l ↦ N - h l).rowLen s =
      Fintype.card ι - (ofHeights n h).rowLen (N - 1 - s) := by
    rw [rowLen_ofHeights (fun l ↦ Nat.sub_le _ _), rowLen_ofHeights hhn, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) (fun l ↦ N - 1 - s < h l)]
    rw [Nat.add_sub_cancel_left]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and]
    have := hlt l
    omega
  have hj := j.isLt
  rw [colLen_eq_card_filter _ colLen_zero_ofHeights_le,
    colLen_eq_card_filter _ (colLen_zero_ofHeights_le_of_le fun l ↦ (hlt l).le)]
  simp only [Fin.val_cast, Fin.val_rev]
  have hle (s : ℕ) : (ofHeights n h).rowLen s ≤ Fintype.card ι := by
    rw [← hD]
    exact (ofHeights n h).rowLen_anti 0 s (Nat.zero_le s)
  rw [show (range N).filter (fun s ↦ (ofHeights n h).rowLen 0 - (j + 1) <
      (ofHeights N fun l ↦ N - h l).rowLen s) =
      (range N).filter (fun s ↦ ¬ (j : ℕ) < (ofHeights n h).rowLen (N - 1 - s)) by
    ext s
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hs, h'⟩
      rw [hrow s hs] at h'
      have := hle (N - 1 - s)
      exact ⟨hs, by omega⟩
    · rintro ⟨hs, h'⟩
      rw [hrow s hs]
      have := hle (N - 1 - s)
      exact ⟨hs, by omega⟩]
  rw [card_filter, card_filter, ← sum_range_reflect, ← sum_add_distrib]
  rw [show ∑ s ∈ range N, ((if ¬ (j : ℕ) < (ofHeights n h).rowLen (N - 1 - (N - 1 - s)) then 1
      else 0) + if (j : ℕ) < (ofHeights n h).rowLen s then 1 else 0) = ∑ _s ∈ range N, 1 from
    sum_congr rfl fun s hs ↦ by
      rw [mem_range] at hs
      rw [show N - 1 - (N - 1 - s) = s by omega]
      split_ifs <;> simp_all]
  simp

end YoungDiagram
