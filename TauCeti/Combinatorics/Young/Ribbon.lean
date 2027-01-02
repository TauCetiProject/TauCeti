/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Descent
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# Ribbon shapes and their tableaux

The **ribbon** of a composition `c = (c₀, …, c_{k-1})` of `n` is the skew shape with `k` rows in
which row `i`, counted from the bottom, has `cᵢ` cells, and the first cell of each row lies
directly above the last cell of the row below it. With rows numbered downwards from `0`, as for
Young diagrams, the block `i` of `c` fills row `k - 1 - i`. The ribbon is the skew shape
`c.ribbonOuter / c.ribbonInner`; its skew Schur polynomial is the ribbon Schur polynomial.

Reading the cells of the ribbon from the bottom row to the top row, each row from left to right,
numbers them `0, …, n - 1` (`Composition.ribbonCellEquiv`): the position `t` in the block `i`
sits in row `k - 1 - i` and column `t - i` (`Composition.ribbonCell`). Two consecutive cells lie
in the same row when their positions lie in the same block; otherwise the later cell lies directly
above the earlier one. So a semistandard filling of the ribbon is the same as a word that weakly
increases within each block of `c` and strictly decreases from the last letter of each block to the
first letter of the next, that is, a word whose descent composition
`Composition.ofDescentSet n (TauCeti.descentSet w)` is `c`
(`Composition.ofDescentSet_descentSet_eq_iff`), and `Composition.ribbonTableauEquiv` identifies
the two. This is the word model of ribbon Schur polynomials.

## Main definitions

* `Composition.ribbonOuter`, `Composition.ribbonInner`: the outer and inner diagrams of the ribbon.
* `Composition.ribbonCell`: the cell of the ribbon at a position.
* `Composition.ribbonTableauEquiv`: semistandard tableaux of the ribbon of `c` with entries below
  `N` are the words in `Fin N` with descent composition `c`.

## Main results

* `Composition.mem_ribbonOuter`, `Composition.mem_ribbonInner`: the cells of the two diagrams.
* `Composition.rowLen_ribbonOuter`, `Composition.rowLen_ribbonInner`,
  `Composition.colLen_zero_ribbonOuter`: the row lengths of the two diagrams, and the number of
  rows.
* `Composition.rowLen_ribbonOuter_of_lt`, `Composition.rowLen_ribbonOuter_succ`,
  `Composition.rowLen_ribbonOuter_eq_zero_of_length_le`,
  `Composition.rowLen_ribbonInner_eq_zero_of_length_le`:
  each row of the ribbon holds one block, consecutive rows overlap in exactly one column, and the
  outer rows from `ℓ(c)` and the inner rows from `ℓ(c) - 1` on are empty.
* `Composition.card_ribbonOuter_sub_card_ribbonInner`,
  `Composition.add_card_ribbonInner_eq_card_ribbonOuter`: the ribbon of a composition of `n` has
  `n` cells.
* `Composition.card_ribbonOuter_of_ribbonInner_eq_bot`: a ribbon with empty inner diagram has an
  outer diagram of `n` cells.
* `Composition.ribbonInner_single`, `Composition.colLen_ribbonOuter_single_le`: the ribbon of `(n)`
  is a row, with empty inner diagram.
* `Composition.ribbonInner_ones`, `Composition.rowLen_ribbonOuter_ones_le`: the ribbon of
  `(1, …, 1)` is a column, with empty inner diagram.
* `Composition.content_apply_eq_card_ribbonTableauEquiv`: a ribbon tableau contains each letter as
  often as its word.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5,
  Example 21.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  §7.23.
-/

public section

open Finset

namespace Composition

variable {n : ℕ} (c : Composition n)

/-! ### The ribbon shape -/

/-- The outer diagram of the ribbon of `c`. Its row `r < ℓ(c)` holds the block `ℓ(c) - 1 - r` of
`c`, and has length `c.sizeUpTo (ℓ(c) - r) - (ℓ(c) - 1 - r)`; see `Composition.mem_ribbonOuter`. -/
def ribbonOuter : YoungDiagram where
  cells := (range c.length ×ˢ range n).filter fun x =>
    x.2 + (c.length - 1 - x.1) < c.sizeUpTo (c.length - x.1)
  isLowerSet := by
    rintro ⟨r, j⟩ ⟨r', j'⟩ ⟨hr, hj⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    have h₁ := c.sizeUpTo_add_sub_le (a := c.length - r) (b := c.length - r') (by omega) (by omega)
    omega

/-- The inner diagram of the ribbon of `c`. Its row `r < ℓ(c)` has length
`c.sizeUpTo (ℓ(c) - 1 - r) - (ℓ(c) - 1 - r)`; see `Composition.mem_ribbonInner`. -/
def ribbonInner : YoungDiagram where
  cells := (range c.length ×ˢ range n).filter fun x =>
    x.2 + (c.length - 1 - x.1) < c.sizeUpTo (c.length - 1 - x.1)
  isLowerSet := by
    rintro ⟨r, j⟩ ⟨r', j'⟩ ⟨hr, hj⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    have h₁ := c.sizeUpTo_add_sub_le (a := c.length - 1 - r) (b := c.length - 1 - r')
      (by omega) (by omega)
    omega

/-- A cell lies in the outer diagram of the ribbon when its row `r` is a row of the ribbon and its
column lies before the end `c.sizeUpTo (ℓ(c) - r) - (ℓ(c) - 1 - r)` of the block in that row. -/
@[simp]
theorem mem_ribbonOuter {x : ℕ × ℕ} :
    x ∈ c.ribbonOuter ↔
      x.1 < c.length ∧ x.2 + (c.length - 1 - x.1) < c.sizeUpTo (c.length - x.1) := by
  rw [← YoungDiagram.mem_cells]
  simp only [ribbonOuter, mem_filter, mem_product, mem_range]
  have := c.sizeUpTo_le (c.length - x.1)
  omega

/-- A cell lies in the inner diagram of the ribbon when its row `r` is a row of the ribbon and its
column lies before the start `c.sizeUpTo (ℓ(c) - 1 - r) - (ℓ(c) - 1 - r)` of the block in that
row. -/
@[simp]
theorem mem_ribbonInner {x : ℕ × ℕ} :
    x ∈ c.ribbonInner ↔
      x.1 < c.length ∧ x.2 + (c.length - 1 - x.1) < c.sizeUpTo (c.length - 1 - x.1) := by
  rw [← YoungDiagram.mem_cells]
  simp only [ribbonInner, mem_filter, mem_product, mem_range]
  have := c.sizeUpTo_le (c.length - 1 - x.1)
  omega

/-- The inner diagram of a ribbon lies inside its outer diagram. -/
theorem ribbonInner_le_ribbonOuter : c.ribbonInner ≤ c.ribbonOuter := by
  intro x hx
  rw [mem_ribbonInner] at hx
  rw [mem_ribbonOuter]
  have hle : c.length - 1 - x.1 ≤ c.length - x.1 := by omega
  have := c.monotone_sizeUpTo hle
  omega

/-- A cell of the ribbon is a cell of the outer diagram outside the inner one: its row `r` is a
row of the ribbon, and `j + (ℓ(c) - 1 - r)` lies in the block `ℓ(c) - 1 - r`. -/
theorem mem_ribbon_iff {x : ℕ × ℕ} :
    x ∈ c.ribbonOuter.cells \ c.ribbonInner.cells ↔
      x.1 < c.length ∧ c.sizeUpTo (c.length - 1 - x.1) ≤ x.2 + (c.length - 1 - x.1) ∧
        x.2 + (c.length - 1 - x.1) < c.sizeUpTo (c.length - 1 - x.1 + 1) := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_ribbonOuter,
    mem_ribbonInner]
  -- In a row `x.1 < ℓ(c)` of the ribbon, the block after `ℓ(c) - 1 - x.1` is `ℓ(c) - x.1`.
  by_cases hx : x.1 < c.length
  · have hrow : c.length - 1 - x.1 + 1 = c.length - x.1 := by omega
    rw [hrow]
    omega
  · simp only [hx, false_and, not_false_eq_true, and_true]

/-- The row `r` of the outer diagram of the ribbon has length
`c.sizeUpTo (ℓ(c) - r) - (ℓ(c) - 1 - r)`; for `r ≥ ℓ(c)` both sides are `0`. -/
theorem rowLen_ribbonOuter (r : ℕ) :
    c.ribbonOuter.rowLen r = c.sizeUpTo (c.length - r) - (c.length - 1 - r) :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    simp only [mem_ribbonOuter]
    rcases lt_or_ge r c.length with hr | hr
    · omega
    · rw [show c.length - r = 0 by omega, sizeUpTo_zero]
      omega

/-- The row `r` of the inner diagram of the ribbon has length
`c.sizeUpTo (ℓ(c) - 1 - r) - (ℓ(c) - 1 - r)`; for `r ≥ ℓ(c)` both sides are `0`. -/
theorem rowLen_ribbonInner (r : ℕ) :
    c.ribbonInner.rowLen r = c.sizeUpTo (c.length - 1 - r) - (c.length - 1 - r) :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    simp only [mem_ribbonInner]
    rcases lt_or_ge r c.length with hr | hr
    · omega
    · rw [show c.length - 1 - r = 0 by omega, sizeUpTo_zero]
      omega

/-- Row `r < ℓ(c)` of the ribbon of `c` holds the block `ℓ(c) - 1 - r` of `c`. -/
theorem rowLen_ribbonOuter_of_lt {r : ℕ} (hr : r < c.length) :
    c.ribbonOuter.rowLen r =
      c.ribbonInner.rowLen r + c.blocks[c.length - 1 - r]'(by rw [blocks_length]; omega) := by
  have hsucc := c.sizeUpTo_succ (i := c.length - 1 - r) (by omega)
  have hlow := c.le_sizeUpTo (b := c.length - 1 - r) (by omega)
  rw [rowLen_ribbonOuter, rowLen_ribbonInner, show c.length - r = c.length - 1 - r + 1 by omega,
    hsucc]
  omega

/-- Consecutive rows of the ribbon of `c` overlap in exactly one column: row `r + 1` of the outer
diagram ends one column after row `r` of the inner diagram. -/
theorem rowLen_ribbonOuter_succ {r : ℕ} (hr : r + 1 < c.length) :
    c.ribbonOuter.rowLen (r + 1) = c.ribbonInner.rowLen r + 1 := by
  have hlow := c.le_sizeUpTo (b := c.length - 1 - r) (by omega)
  rw [rowLen_ribbonOuter, rowLen_ribbonInner,
    show c.length - (r + 1) = c.length - 1 - r by omega]
  omega

/-- The rows `r ≥ ℓ(c)` of the outer diagram of the ribbon are empty. -/
theorem rowLen_ribbonOuter_eq_zero_of_length_le {r : ℕ} (hr : c.length ≤ r) :
    c.ribbonOuter.rowLen r = 0 := by
  rw [rowLen_ribbonOuter, Nat.sub_eq_zero_of_le hr, sizeUpTo_zero, Nat.zero_sub]

/-- The inner diagram of the ribbon has at most `ℓ(c) - 1` rows: its rows `r` with
`ℓ(c) - 1 ≤ r` are empty. -/
theorem rowLen_ribbonInner_eq_zero_of_length_le {r : ℕ} (hr : c.length ≤ r + 1) :
    c.ribbonInner.rowLen r = 0 := by
  rw [rowLen_ribbonInner, Nat.sub_eq_zero_of_le (by omega : c.length - 1 ≤ r), sizeUpTo_zero,
    Nat.zero_sub]

/-- The outer diagram of the ribbon of `c` has `ℓ(c)` rows. -/
@[simp]
theorem colLen_zero_ribbonOuter : c.ribbonOuter.colLen 0 = c.length :=
  eq_of_forall_lt_iff fun r => by
    rw [← YoungDiagram.mem_iff_lt_colLen]
    have h := c.le_sizeUpTo (b := c.length - r) (Nat.sub_le _ _)
    simp only [mem_ribbonOuter]
    omega

/-- The inner diagram of the ribbon of `c` has at most `ℓ(c)` rows. -/
theorem colLen_zero_ribbonInner_le : c.ribbonInner.colLen 0 ≤ c.length :=
  not_lt.1 fun h => by simpa using YoungDiagram.mem_iff_lt_colLen.2 h

/-- The ribbon of the composition `(n)` with a single block is one row: its inner diagram is
empty. -/
@[simp]
theorem ribbonInner_single (h : 0 < n) : (single n h).ribbonInner = ⊥ := by
  ext x
  simp

/-- The ribbon of the composition `(n)` with a single block is one row: its outer diagram has no
second row. -/
theorem colLen_ribbonOuter_single_le (h : 0 < n) : (single n h).ribbonOuter.colLen 0 ≤ 1 := by
  simp

/-- The ribbon of the composition `(1, …, 1)` is one column: its inner diagram is empty. -/
@[simp]
theorem ribbonInner_ones : (ones n).ribbonInner = ⊥ := by
  ext x
  simp only [YoungDiagram.mem_cells, mem_ribbonInner, ones_length, ones_sizeUpTo,
    YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
  omega

/-- The ribbon of the composition `(1, …, 1)` is one column: its outer diagram has no second
column. -/
theorem rowLen_ribbonOuter_ones_le : (ones n).ribbonOuter.rowLen 0 ≤ 1 := by
  by_contra hc
  have := YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hc)
  simp only [mem_ribbonOuter, ones_length, ones_sizeUpTo] at this
  omega

/-! ### Positions and cells -/

/-- The cell of the ribbon of `c` at the position `t`: the block `i` of `t` lies in the row
`ℓ(c) - 1 - i`, and `t` lies in the column `t - i`. -/
def ribbonCell (t : Fin n) : ℕ × ℕ :=
  (c.length - 1 - (c.index t : ℕ), (t : ℕ) - c.index t)

/-- Unfolds `Composition.ribbonCell`. -/
theorem ribbonCell_def (t : Fin n) :
    c.ribbonCell t = (c.length - 1 - (c.index t : ℕ), (t : ℕ) - c.index t) :=
  (rfl)

/-- The cell at a position is a cell of the ribbon. -/
theorem ribbonCell_mem (t : Fin n) :
    c.ribbonCell t ∈ c.ribbonOuter.cells \ c.ribbonInner.cells := by
  have h₁ := (c.index t).isLt
  have h₂ := c.val_index_le t
  have h₃ := c.sizeUpTo_index_le t
  have h₄ := c.lt_sizeUpTo_index_succ t
  have hrow : c.length - 1 - (c.length - 1 - c.index t) = c.index t := by omega
  have hpos : (t : ℕ) - c.index t + c.index t = t := Nat.sub_add_cancel h₂
  rw [mem_ribbon_iff, ribbonCell_def]
  dsimp only
  rw [hrow, hpos]
  exact ⟨by omega, h₃, h₄⟩

variable {c}

/-- For a cell `(r, j)` of the ribbon, `j + (ℓ(c) - 1 - r)` is less than `n`, so it is a position
in `Fin n`. -/
theorem lt_of_mem_ribbon {x : ℕ × ℕ} (hx : x ∈ c.ribbonOuter.cells \ c.ribbonInner.cells) :
    x.2 + (c.length - 1 - x.1) < n := by
  have := (c.mem_ribbon_iff.mp hx).2.2
  have := c.sizeUpTo_le (c.length - 1 - x.1 + 1)
  omega

/-- A cell of the ribbon in the row `r` lies in the block `ℓ(c) - 1 - r`. -/
theorem val_index_of_mem_ribbon {x : ℕ × ℕ}
    (hx : x ∈ c.ribbonOuter.cells \ c.ribbonInner.cells) :
    (c.index ⟨x.2 + (c.length - 1 - x.1), lt_of_mem_ribbon hx⟩ : ℕ) = c.length - 1 - x.1 :=
  (c.val_index_eq_iff _ _).mpr (c.mem_ribbon_iff.mp hx).2

/-- The position of the cell at a position is that position. -/
theorem ribbonCell_snd_add (t : Fin n) :
    (c.ribbonCell t).2 + (c.length - 1 - (c.ribbonCell t).1) = t := by
  have := (c.index t).isLt
  have := c.val_index_le t
  rw [ribbonCell_def]
  omega

/-- The cell at the position of a cell of the ribbon is that cell. -/
theorem ribbonCell_mk {x : ℕ × ℕ} (hx : x ∈ c.ribbonOuter.cells \ c.ribbonInner.cells) :
    c.ribbonCell ⟨x.2 + (c.length - 1 - x.1), lt_of_mem_ribbon hx⟩ = x := by
  have h := val_index_of_mem_ribbon hx
  have h₁ := (c.mem_ribbon_iff.mp hx).1
  rw [ribbonCell_def, h]
  ext <;> dsimp only <;> omega

variable (c)

/-- The cells of the ribbon of a composition of `n` are numbered by the positions `0, …, n - 1`,
reading the rows from the bottom up, each from left to right. -/
def ribbonCellEquiv : Fin n ≃ ↥(c.ribbonOuter.cells \ c.ribbonInner.cells) where
  toFun t := ⟨c.ribbonCell t, c.ribbonCell_mem t⟩
  invFun x := ⟨x.val.2 + (c.length - 1 - x.val.1), lt_of_mem_ribbon x.property⟩
  left_inv t := Fin.ext (c.ribbonCell_snd_add t)
  right_inv x := Subtype.ext (ribbonCell_mk x.property)

/-- The numbering of the cells of a ribbon sends a position to its cell. -/
@[simp]
theorem coe_ribbonCellEquiv_apply (t : Fin n) : (c.ribbonCellEquiv t : ℕ × ℕ) = c.ribbonCell t :=
  (rfl)

/-- The numbering of the cells of a ribbon sends the cell `(r, j)` to the position
`j + (ℓ(c) - 1 - r)`. -/
@[simp]
theorem val_ribbonCellEquiv_symm_apply (x : ↥(c.ribbonOuter.cells \ c.ribbonInner.cells)) :
    (c.ribbonCellEquiv.symm x : ℕ) = x.val.2 + (c.length - 1 - x.val.1) :=
  (rfl)

/-- **The ribbon of a composition of `n` has `n` cells.** -/
theorem card_ribbonOuter_sub_card_ribbonInner : c.ribbonOuter.card - c.ribbonInner.card = n := by
  rw [YoungDiagram.card, YoungDiagram.card,
    ← card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr c.ribbonInner_le_ribbonOuter),
    ← Fintype.card_coe, ← Fintype.card_congr c.ribbonCellEquiv, Fintype.card_fin]

/-- **The ribbon of a composition of `n` has `n` cells**, without truncated subtraction: the outer
diagram has `n` more cells than the inner one. -/
theorem add_card_ribbonInner_eq_card_ribbonOuter :
    n + c.ribbonInner.card = c.ribbonOuter.card := by
  have h₁ := c.card_ribbonOuter_sub_card_ribbonInner
  have h₂ := Finset.card_le_card (YoungDiagram.cells_subset_iff.2 c.ribbonInner_le_ribbonOuter)
  simp only [YoungDiagram.card] at h₁ ⊢
  omega

/-- A ribbon whose inner diagram is empty has an outer diagram of `n` cells. -/
theorem card_ribbonOuter_of_ribbonInner_eq_bot (h : c.ribbonInner = ⊥) :
    c.ribbonOuter.card = n := by
  simpa only [h, YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, Nat.sub_zero] using
    c.card_ribbonOuter_sub_card_ribbonInner

/-- Two consecutive positions in the same block are in consecutive columns of the same row. -/
theorem ribbonCell_of_index_eq {t t' : Fin n} (h : (t' : ℕ) = t + 1)
    (hi : c.index t = c.index t') :
    c.ribbonCell t' = ((c.ribbonCell t).1, (c.ribbonCell t).2 + 1) := by
  have := c.val_index_le t
  rw [ribbonCell_def, ribbonCell_def, ← hi]
  exact Prod.ext (by dsimp only) (by dsimp only; omega)

/-- Two consecutive positions in different blocks are in the same column, the later one in the
row directly above the earlier one. -/
theorem ribbonCell_of_index_ne {t t' : Fin n} (h : (t' : ℕ) = t + 1)
    (hi : c.index t ≠ c.index t') :
    (c.ribbonCell t').1 + 1 = (c.ribbonCell t).1 ∧ (c.ribbonCell t').2 = (c.ribbonCell t).2 := by
  have hle : c.index t ≤ c.index t' := c.index_mono (by rw [Fin.le_def]; omega)
  have hlt : (c.index t' : ℕ) < c.index t + 2 := by
    rw [c.index_lt_iff]
    have h₁ := c.lt_sizeUpTo_index_succ t
    rw [Fin.val_succ] at h₁
    rcases lt_or_ge ((c.index t : ℕ) + 1) c.length with hk | hk
    · have := c.sizeUpTo_strict_mono hk
      rw [← one_add_one_eq_two, ← add_assoc]
      omega
    · rw [c.sizeUpTo_ofLength_le _ (by omega)]
      exact t'.isLt
  have hne : (c.index t : ℕ) ≠ c.index t' := fun h' => hi (Fin.ext h')
  have := c.val_index_le t
  have := (c.index t').isLt
  rw [Fin.le_def] at hle
  rw [ribbonCell_def, ribbonCell_def]
  dsimp only
  omega

/-! ### Ribbon tableaux as words -/

variable {N : ℕ}

/-- The word of a ribbon tableau: its entries at the positions `0, …, n - 1` of the ribbon. -/
private def ribbonWord (T : TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter) :
    Fin n → Fin N :=
  fun t => ⟨T.val (c.ribbonCell t).1 (c.ribbonCell t).2, T.entry_lt (c.ribbonCell_mem t)⟩

/-- The word of a ribbon tableau reads the entry in the cell of each position. -/
private theorem val_ribbonWord_apply (T : TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter)
    (t : Fin n) : (ribbonWord c T t : ℕ) = T.val (c.ribbonCell t).1 (c.ribbonCell t).2 :=
  (rfl)

/-- The descent composition of the word of a ribbon tableau of `c` is `c`. -/
private theorem ofDescentSet_descentSet_ribbonWord
    (T : TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter) :
    ofDescentSet n (TauCeti.descentSet (ribbonWord c T)) = c := by
  refine ofDescentSet_descentSet_eq_iff.mpr fun t t' h => ?_
  rw [(c.index_mono (Fin.le_def.mpr (by omega))).lt_iff_ne]
  have hmem := c.ribbonCell_mem t'
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hmem
  by_cases hi : c.index t = c.index t'
  · have hc := c.ribbonCell_of_index_eq h hi
    simp only [ribbonWord, Fin.mk_lt_mk, ne_eq, hi, not_true_eq_false, iff_false, not_lt]
    rw [hc] at hmem ⊢
    exact T.val.row_weak (Nat.lt_succ_self _) hmem.1
  · obtain ⟨h₁, h₂⟩ := c.ribbonCell_of_index_ne h hi
    have hmem' := c.ribbonCell_mem t
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hmem'
    have hc : c.ribbonCell t = ((c.ribbonCell t').1 + 1, (c.ribbonCell t').2) :=
      Prod.ext h₁.symm h₂.symm
    simp only [ribbonWord, Fin.mk_lt_mk, ne_eq, hi, not_false_eq_true, iff_true, hc] at hmem' ⊢
    exact T.val.col_strict (Nat.lt_succ_self _) hmem.2 hmem'.1

/-- The entries of the ribbon tableau of a word: the letter at the position of each cell of the
ribbon, and `0` elsewhere. -/
private def ribbonEntry (w : Fin n → Fin N) (r j : ℕ) : ℕ :=
  if h : (r, j) ∈ c.ribbonOuter.cells \ c.ribbonInner.cells then
    w ⟨j + (c.length - 1 - r), lt_of_mem_ribbon h⟩ else 0

private theorem ribbonEntry_of_mem (w : Fin n → Fin N) {r j : ℕ}
    (h : (r, j) ∈ c.ribbonOuter.cells \ c.ribbonInner.cells) :
    ribbonEntry c w r j = w ⟨j + (c.length - 1 - r), lt_of_mem_ribbon h⟩ := by
  simp only [ribbonEntry, h, ↓reduceDIte]

private theorem ribbonEntry_of_notMem (w : Fin n → Fin N) {r j : ℕ}
    (h : (r, j) ∉ c.ribbonOuter.cells \ c.ribbonInner.cells) : ribbonEntry c w r j = 0 := by
  simp only [ribbonEntry, h, ↓reduceDIte]

/-- Down a column of the ribbon, the entries of the tableau of a word strictly increase. -/
private theorem ribbonEntry_lt_succ {w : Fin n → Fin N}
    (hw : ofDescentSet n (TauCeti.descentSet w) = c) {r j : ℕ} (h₁ : (r, j) ∉ c.ribbonInner)
    (h₂ : (r + 1, j) ∈ c.ribbonOuter) :
    ribbonEntry c w r j < ribbonEntry c w (r + 1) j := by
  obtain ⟨hm₁, hm₂⟩ := YoungDiagram.mem_cells_sdiff_of_le
    (Prod.mk_le_mk.mpr ⟨Nat.le_succ r, le_rfl⟩) h₁ h₂
  rw [ribbonEntry_of_mem c w hm₁, ribbonEntry_of_mem c w hm₂, ← Fin.lt_def]
  have hi₁ := val_index_of_mem_ribbon hm₁
  have hi₂ := val_index_of_mem_ribbon hm₂
  have hr := (c.mem_ribbon_iff.mp hm₂).1
  dsimp only at hi₁ hi₂ hr
  exact (ofDescentSet_descentSet_eq_iff.mp hw _ _ (by dsimp only; omega)).mpr
    (Fin.lt_def.mpr (by omega))

private theorem ribbonEntry_lt {w : Fin n → Fin N}
    (hw : ofDescentSet n (TauCeti.descentSet w) = c) {r j : ℕ} (h₁ : (r, j) ∉ c.ribbonInner) :
    ∀ d, (r + d + 1, j) ∈ c.ribbonOuter → ribbonEntry c w r j < ribbonEntry c w (r + d + 1) j
  | 0, h₂ => ribbonEntry_lt_succ c hw h₁ h₂
  | d + 1, h₂ => by
    have hm := (YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩) h₁
      (c.ribbonOuter.up_left_mem (Nat.le_succ _) le_rfl h₂)).2
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hm
    exact (ribbonEntry_lt hw h₁ d hm.1).trans (ribbonEntry_lt_succ c hw hm.2 h₂)

/-- The skew tableau of the ribbon filled by a word with descent composition `c`. -/
private def ribbonSkewTableau (w : Fin n → Fin N) (hw : ofDescentSet n (TauCeti.descentSet w) = c) :
    TauCeti.SkewSemistandardYoungTableau c.ribbonInner c.ribbonOuter :=
    { entry := ribbonEntry c w
      le := c.ribbonInner_le_ribbonOuter
      row_weak' := fun {r j₁ j₂} hj h₁ h₂ => by
        obtain ⟨hm₁, hm₂⟩ := YoungDiagram.mem_cells_sdiff_of_le
          (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩) h₁ h₂
        rw [ribbonEntry_of_mem c w hm₁, ribbonEntry_of_mem c w hm₂, ← Fin.le_def]
        refine (c.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le).mp
          (congrArg boundaries hw).subset (by rw [Fin.le_def]; dsimp only; omega) (Fin.ext ?_)
        rw [val_index_of_mem_ribbon hm₁, val_index_of_mem_ribbon hm₂]
      col_strict' := fun {r₁ r₂ j} hr h₁ h₂ => by
        obtain ⟨d, rfl⟩ : ∃ d, r₂ = r₁ + d + 1 := ⟨r₂ - r₁ - 1, by omega⟩
        exact ribbonEntry_lt c hw h₁ d h₂
      zeros_inner' := fun h =>
        ribbonEntry_of_notMem c w fun hm => (Finset.mem_sdiff.mp hm).2 h
      zeros' := fun h => ribbonEntry_of_notMem c w fun hm => h (Finset.mem_sdiff.mp hm).1 }

/-- The entries of the skew tableau of a word are given by `ribbonEntry`. -/
private theorem ribbonSkewTableau_apply (w : Fin n → Fin N)
    (hw : ofDescentSet n (TauCeti.descentSet w) = c) (r j : ℕ) :
    ribbonSkewTableau c w hw r j = ribbonEntry c w r j :=
  (rfl)

/-- The ribbon tableau of a word with descent composition `c`. -/
private def ribbonTableau (w : Fin n → Fin N) (hw : ofDescentSet n (TauCeti.descentSet w) = c) :
    TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter :=
  ⟨ribbonSkewTableau c w hw, fun r j h => by
    rw [ribbonSkewTableau_apply, ribbonEntry_of_mem c w h]
    exact Fin.isLt _⟩

/-- The entries of the ribbon tableau of a word are given by `ribbonEntry`. -/
private theorem ribbonTableau_val_apply (w : Fin n → Fin N)
    (hw : ofDescentSet n (TauCeti.descentSet w) = c) (r j : ℕ) :
    (ribbonTableau c w hw).val r j = ribbonEntry c w r j :=
  (rfl)

/-- **Ribbon tableaux are words.** The semistandard tableaux of the ribbon of `c` with entries
below `N` correspond to the words `Fin n → Fin N` whose descent composition is `c`: the word of a
tableau lists its entries along the ribbon, from the bottom row to the top row, each row from left
to right. -/
def ribbonTableauEquiv (N : ℕ) :
    TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter ≃
      {w : Fin n → Fin N // ofDescentSet n (TauCeti.descentSet w) = c} where
  toFun T := ⟨ribbonWord c T, ofDescentSet_descentSet_ribbonWord c T⟩
  invFun w := ribbonTableau c w.val w.property
  left_inv T := by
    refine TauCeti.BoundedSkewSSYT.ext fun r j h => ?_
    rw [ribbonTableau_val_apply, ribbonEntry_of_mem c _ h, val_ribbonWord_apply, ribbonCell_mk h]
  right_inv w := by
    refine Subtype.ext (funext fun t => Fin.ext ?_)
    rw [val_ribbonWord_apply, ribbonTableau_val_apply,
      ribbonEntry_of_mem c w.val (r := (c.ribbonCell t).1) (j := (c.ribbonCell t).2)
        (c.ribbonCell_mem t)]
    simp only [ribbonCell_snd_add]

/-- The word of a ribbon tableau reads its entries along the ribbon. -/
@[simp]
theorem val_ribbonTableauEquiv_apply (T : TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter)
    (t : Fin n) :
    ((c.ribbonTableauEquiv N T).val t : ℕ) = T.val (c.ribbonCell t).1 (c.ribbonCell t).2 :=
  (rfl)

/-- The ribbon tableau of a word carries the letter at each position in the cell of that
position. -/
@[simp]
theorem ribbonTableauEquiv_symm_apply_ribbonCell
    (w : {w : Fin n → Fin N // ofDescentSet n (TauCeti.descentSet w) = c}) (t : Fin n) :
    ((c.ribbonTableauEquiv N).symm w).val (c.ribbonCell t).1 (c.ribbonCell t).2 = w.val t := by
  simpa using (val_ribbonTableauEquiv_apply c ((c.ribbonTableauEquiv N).symm w) t).symm

/-- A ribbon tableau contains each letter as often as its word does. -/
theorem content_apply_eq_card_ribbonTableauEquiv
    (T : TauCeti.BoundedSkewSSYT N c.ribbonInner c.ribbonOuter) (a : ℕ) :
    T.val.content a = #{t | ((c.ribbonTableauEquiv N T).val t : ℕ) = a} := by
  rw [TauCeti.SkewSemistandardYoungTableau.content_apply]
  refine (Finset.card_bij (fun t _ => c.ribbonCell t) (fun t ht => ?_) (fun t₁ _ t₂ _ h => ?_)
    (fun x hx => ?_)).symm
  · rw [Finset.mem_filter] at ht ⊢
    exact ⟨c.ribbonCell_mem t, ht.2⟩
  · exact c.ribbonCellEquiv.injective (Subtype.ext h)
  · rw [Finset.mem_filter] at hx
    refine ⟨c.ribbonCellEquiv.symm ⟨x, hx.1⟩, ?_, ?_⟩
    · rw [Finset.mem_filter, val_ribbonTableauEquiv_apply]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← coe_ribbonCellEquiv_apply, Equiv.apply_symm_apply]
      exact hx.2
    · rw [← coe_ribbonCellEquiv_apply, Equiv.apply_symm_apply]

end Composition
