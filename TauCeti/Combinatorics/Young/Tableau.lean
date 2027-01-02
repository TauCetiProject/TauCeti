/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Young.YoungDiagram
-- The pigeonhole principle for the labels of a column.
public import Mathlib.Data.Fintype.Pigeonhole
public import TauCeti.Combinatorics.Young.Diagram
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Young tableaux

A `μ`-tableau is a bijective filling `t : ↥μ.cells ≃ Fin μ.card` of the cells of a Young diagram
`μ` by the labels `Fin μ.card`.  This file defines `YoungTableau`, the row, the column and the
content of a label, and identifies the labels lying in a given row, respectively column, with
the cells of that row, respectively column, of `μ`; counting those labels recovers the row
lengths of `μ` (`YoungTableau.card_filter_rowIndex_eq`) and their partial sums
(`YoungTableau.card_filter_rowIndex_lt`), and the column lengths
(`YoungTableau.card_filter_colIndex_eq`). The latter gives the pigeonhole lemma
`YoungTableau.exists_ne_and_apply_eq_of_lt_colLen`: a filling by fewer values than the length of a
column repeats a value on that column. On top of that it proves the counting lemma
`YoungTableau.colIndex_lt_rowLen_of_injective`: if the row of a label together with the column of
its image under a permutation `u` of the labels determine the label, then that pair of indices is
again a cell of `μ`.  A second counting lemma,
`YoungTableau.card_filter_lt_le_card_filter_rowIndex_lt`, bounds a filling of the labels that is
injective on columns: it takes small values no more often than the row index does, the row filling
`YoungTableau.rowFilling` being the extreme case.  It also defines `YoungTableau.relabel`, the
transitive action of the permutations of the labels on the tableaux of a fixed shape, which is how
two tableaux of the same shape are compared.  Counting the labels below a cutoff `m` that lie in
the first `i + 1` rows (`YoungTableau.rowCount`) recovers the rows of the labels
(`YoungTableau.rowIndex_eq_of_rowCount_eq`) and defines the dominance of tableaux through their
tabloids, `YoungTableau.TabloidDominates`, which exchanging two consecutive labels in increasing
rows can only lower (`YoungTableau.tabloidDominates_relabel_swap`).  Finally it defines
`YoungTableau.transpose`, the `μᵗ`-tableau obtained by reflecting `t` in the diagonal: rows and
columns are exchanged (`YoungTableau.rowIndex_transpose`, `YoungTableau.colIndex_transpose`), and
transposition commutes with relabeling (`YoungTableau.transpose_relabel`).  Every `μᵗ`-tableau is
the transpose of a `μ`-tableau (`YoungTableau.transpose_surjective`).

Note that `YoungTableau μ` is an abbreviation, so that the whole `Equiv` API applies to a tableau
directly.  As a consequence dot notation on a tableau resolves in the `Equiv` namespace, and the
declarations below are to be spelled out, as in `YoungTableau.rowIndex t`.

A `μ`-tableau is not required to be row- or column-increasing.  The strictly row- and
column-increasing ones are `TauCeti.StandardYoungTableau`, whose `toTableau` field is a `μ`-tableau
in the present sense; Mathlib's `SemistandardYoungTableau` is a different notion again, a filling
of `μ` by natural numbers that is weakly increasing along each row and strictly increasing down
each column (represented as a function `ℕ → ℕ → ℕ` vanishing outside `μ`), with no bijectivity
requirement.  The three notions are kept distinct.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 7.1.
-/

public section

namespace TauCeti

/-- A `μ`-tableau: a bijective filling of the cells of the Young diagram `μ` by the labels
`Fin μ.card`. -/
abbrev YoungTableau (μ : YoungDiagram) : Type := ↥μ.cells ≃ Fin μ.card

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The row of the cell of `μ` carrying the label `k` in the tableau `t`. -/
def rowIndex (t : YoungTableau μ) (k : Fin μ.card) : ℕ := (t.symm k : ℕ × ℕ).1

/-- The column of the cell of `μ` carrying the label `k` in the tableau `t`. -/
def colIndex (t : YoungTableau μ) (k : Fin μ.card) : ℕ := (t.symm k : ℕ × ℕ).2

/-- The row of a label is the first coordinate of the cell carrying it.  This is not a `simp`
lemma: `rowIndex` is the normal form, and `rowIndex_apply` computes it on a label presented as
the value of `t`. -/
theorem rowIndex_def (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex t k = (t.symm k : ℕ × ℕ).1 := by
  rw [rowIndex]

/-- The column of a label is the second coordinate of the cell carrying it.  As for
`rowIndex_def`, this is not a `simp` lemma. -/
theorem colIndex_def (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex t k = (t.symm k : ℕ × ℕ).2 := by
  rw [colIndex]

@[simp]
theorem rowIndex_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    rowIndex t (t c) = (c : ℕ × ℕ).1 := by
  rw [rowIndex_def, Equiv.symm_apply_apply]

@[simp]
theorem colIndex_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    colIndex t (t c) = (c : ℕ × ℕ).2 := by
  rw [colIndex_def, Equiv.symm_apply_apply]

/-- The content of the cell of `μ` carrying the label `k` in the tableau `t`: its column minus
its row, `YoungDiagram.cellContent`. -/
def labelContent (t : YoungTableau μ) (k : Fin μ.card) : ℤ :=
  YoungDiagram.cellContent (t.symm k)

/-- The content of a label is the content of the cell carrying it.  As for `rowIndex_def`, this
is not a `simp` lemma. -/
theorem labelContent_def (t : YoungTableau μ) (k : Fin μ.card) :
    labelContent t k = YoungDiagram.cellContent (t.symm k) := by
  rw [labelContent]

/-- The content of a label is its column minus its row. -/
theorem labelContent_eq_colIndex_sub_rowIndex (t : YoungTableau μ) (k : Fin μ.card) :
    labelContent t k = colIndex t k - rowIndex t k := by
  rw [labelContent_def, YoungDiagram.cellContent_def, colIndex_def, rowIndex_def]

@[simp]
theorem labelContent_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    labelContent t (t c) = YoungDiagram.cellContent c := by
  rw [labelContent_def, Equiv.symm_apply_apply]

/-- A cell of a Young diagram is determined by its row together with its column, so a label of a
tableau is determined by its row and its column. -/
theorem rowIndex_colIndex_injective (t : YoungTableau μ) :
    Function.Injective fun k => (rowIndex t k, colIndex t k) := by
  intro k l h
  simp only [rowIndex_def, colIndex_def, Prod.mk.injEq] at h
  exact t.symm.injective (Subtype.ext (Prod.ext h.1 h.2))

/-- The labels lying in row `i` of a `μ`-tableau are the cells of the `i`-th row of `μ`. -/
def rowFiberEquiv (t : YoungTableau μ) (i : ℕ) :
    {k : Fin μ.card // rowIndex t k = i} ≃ ↥(μ.row i) :=
  -- the two predicates are given explicitly: inferring them from `Iff.rfl` would state the source
  -- subtype through the unfolding of `rowIndex` rather than through `rowIndex` itself
  (Equiv.subtypeEquiv (p := fun k => rowIndex t k = i) (q := fun c : ↥μ.cells => (↑c : ℕ × ℕ).1 = i)
      t.symm fun _ => Iff.rfl).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ μ.cells) fun c => c.1 = i).trans <|
      Equiv.subtypeEquivRight fun _ => by
        rw [YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]

/-- The labels lying in column `j` of a `μ`-tableau are the cells of the `j`-th column of `μ`. -/
def colFiberEquiv (t : YoungTableau μ) (j : ℕ) :
    {k : Fin μ.card // colIndex t k = j} ≃ ↥(μ.col j) :=
  -- as for `rowFiberEquiv`, the two predicates are given explicitly
  (Equiv.subtypeEquiv (p := fun k => colIndex t k = j) (q := fun c : ↥μ.cells => (↑c : ℕ × ℕ).2 = j)
      t.symm fun _ => Iff.rfl).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ μ.cells) fun c => c.2 = j).trans <|
      Equiv.subtypeEquivRight fun _ => by
        rw [YoungDiagram.mem_col_iff, YoungDiagram.mem_cells]

-- This and `colFiberEquiv_apply_coe` are the defining equations of the two fiber equivalences: in
-- each chain only the leading `Equiv.subtypeEquiv` moves the underlying cell, by applying `t.symm`,
-- while `Equiv.subtypeSubtypeEquivSubtypeInter` and `Equiv.subtypeEquivRight` change only the
-- predicate, so the two sides differ by subtype coercions alone and hold by `rfl`.  The definitions
-- are deliberately not `@[expose]`d, so the pre-bump `simp [rowFiberEquiv]` has nothing to unfold;
-- the parentheses in `(rfl)` keep the definitional step inside this module, leaving these lemmas
-- and the `_symm_apply_coe` pair below as the whole interface for importers.
@[simp]
theorem rowFiberEquiv_apply_coe (t : YoungTableau μ) (i : ℕ)
    (k : {k : Fin μ.card // rowIndex t k = i}) :
    (rowFiberEquiv t i k : ℕ × ℕ) = (t.symm k.val : ℕ × ℕ) := (rfl)

@[simp]
theorem colFiberEquiv_apply_coe (t : YoungTableau μ) (j : ℕ)
    (k : {k : Fin μ.card // colIndex t k = j}) :
    (colFiberEquiv t j k : ℕ × ℕ) = (t.symm k.val : ℕ × ℕ) := (rfl)

/-- The label attached to a cell of row `i` is the label of that cell in the tableau. -/
@[simp]
theorem rowFiberEquiv_symm_apply_coe (t : YoungTableau μ) (i : ℕ) (c : ↥(μ.row i)) :
    ((rowFiberEquiv t i).symm c : Fin μ.card) =
      t ⟨(c : ℕ × ℕ), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_row_iff.mp c.property).1⟩
          := by
  apply t.symm.injective
  rw [Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [← rowFiberEquiv_apply_coe, Equiv.apply_symm_apply]

/-- The label attached to a cell of column `j` is the label of that cell in the tableau. -/
@[simp]
theorem colFiberEquiv_symm_apply_coe (t : YoungTableau μ) (j : ℕ) (c : ↥(μ.col j)) :
    ((colFiberEquiv t j).symm c : Fin μ.card) =
      t ⟨(c : ℕ × ℕ), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_col_iff.mp c.property).1⟩
          := by
  apply t.symm.injective
  rw [Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [← colFiberEquiv_apply_coe, Equiv.apply_symm_apply]

/-! ## Cells and labels -/

/-- The row and the column of a label are the coordinates of a cell of `μ`. -/
theorem rowIndex_colIndex_mem (t : YoungTableau μ) (x : Fin μ.card) :
    (rowIndex t x, colIndex t x) ∈ μ := by
  rw [rowIndex_def, colIndex_def]
  simp

/-- A label lies in a column strictly to the left of the end of its row. -/
theorem colIndex_lt_rowLen (t : YoungTableau μ) (x : Fin μ.card) :
    colIndex t x < μ.rowLen (rowIndex t x) :=
  YoungDiagram.mem_iff_lt_rowLen.mp (rowIndex_colIndex_mem t x)

/-- **The row of a label is below the number of rows.** The label lies in its own column, which is
no longer than the zeroth one. -/
theorem rowIndex_lt_colLen_zero (t : YoungTableau μ) (x : Fin μ.card) :
    rowIndex t x < μ.colLen 0 :=
  (YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem t x)).trans_le
    (μ.colLen_anti 0 _ (Nat.zero_le _))

/-- Every cell of `μ` carries a label. -/
theorem exists_rowIndex_colIndex (t : YoungTableau μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    ∃ x, rowIndex t x = i ∧ colIndex t x = j :=
  ⟨t ⟨(i, j), (YoungDiagram.mem_cells _).mpr h⟩, by simp, by simp⟩

/-- Row `i` of a `μ`-tableau carries `μ.rowLen i` labels. -/
theorem card_filter_rowIndex_eq (t : YoungTableau μ) (i : ℕ) :
    (Finset.univ.filter fun y => rowIndex t y = i).card = μ.rowLen i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (rowFiberEquiv t i), Fintype.card_coe]
  exact (YoungDiagram.rowLen_eq_card μ).symm

/-- Column `j` of a `μ`-tableau carries `μ.colLen j` labels. -/
theorem card_filter_colIndex_eq (t : YoungTableau μ) (j : ℕ) :
    (Finset.univ.filter fun y => colIndex t y = j).card = μ.colLen j := by
  rw [← Fintype.card_subtype, Fintype.card_congr (colFiberEquiv t j), Fintype.card_coe]
  exact (YoungDiagram.colLen_eq_card μ).symm

/-- A filling with fewer values than the length of column `j` repeats a value on that column:
two distinct labels of the column have the same image. -/
theorem exists_ne_and_apply_eq_of_lt_colLen (t : YoungTableau μ) {α : Type*} [Fintype α]
    {j : ℕ} (hn : Fintype.card α < μ.colLen j) (p : Fin μ.card → α) :
    ∃ a b : Fin μ.card, colIndex t a = j ∧ colIndex t b = j ∧ a ≠ b ∧ p a = p b := by
  classical
  have hcard : Fintype.card {ℓ : Fin μ.card // colIndex t ℓ = j} = μ.colLen j := by
    rw [Fintype.card_subtype]
    exact card_filter_colIndex_eq t j
  obtain ⟨a, b, hab, hpab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun ℓ : {ℓ : Fin μ.card // colIndex t ℓ = j} => p ℓ)
      (by rw [hcard]; exact hn)
  exact ⟨a, b, a.property, b.property, fun h => hab (Subtype.ext h), hpab⟩

/-- The labels of a tableau lying in one of its first `k` rows are as many as the cells of the
shape in its first `k` rows. -/
theorem card_filter_rowIndex_lt (t : YoungTableau μ) (k : ℕ) :
    (Finset.univ.filter fun x => rowIndex t x < k).card = (μ.rowLens.take k).sum := by
  classical
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst]
  refine Finset.card_bij (fun x _ => ((t.symm x : ↥μ.cells) : ℕ × ℕ)) (fun x hx => ?_)
    (fun x _ y _ h => t.symm.injective (Subtype.ext h)) fun c hc => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowIndex_def] at hx
    exact Finset.mem_filter.mpr ⟨(t.symm x).property, hx⟩
  · rw [Finset.mem_filter] at hc
    refine ⟨t ⟨c, hc.1⟩, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, rowIndex_apply] using hc.2
    · rw [Equiv.symm_apply_apply]

/-! ## The counting lemma -/

/-- **Row `i` meets the first `k` columns in exactly `min (μ.rowLen i) k` labels.** -/
theorem card_filter_colIndex_lt_and_rowIndex_eq (t : YoungTableau μ) (i k : ℕ) :
    (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).card
      = min (μ.rowLen i) k := by
  have hinj : Set.InjOn (colIndex t)
      ↑(Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact rowIndex_colIndex_injective t (Prod.ext (ha.2.trans hb.2.symm) hab)
  have himg : (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).image
      (colIndex t) = (Finset.range (μ.rowLen i)).filter fun j => j < k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2 ▸ colIndex_lt_rowLen t y, hy1⟩
    · rintro ⟨hj1, hj2⟩
      obtain ⟨y, hy1, hy2⟩ :=
        exists_rowIndex_colIndex t (YoungDiagram.mem_iff_lt_rowLen.mpr hj1)
      exact ⟨y, ⟨hy2 ▸ hj2, hy1⟩, hy2⟩
  have hrange : ((Finset.range (μ.rowLen i)).filter fun j => j < k)
      = Finset.range (min (μ.rowLen i) k) := by
    ext j
    simp
  rw [← Finset.card_image_of_injOn hinj, himg, hrange, Finset.card_range]

/-- **Row `i` meets the first `k` columns of the `u`-image in at most `min (μ.rowLen i) k`
labels**, when the row of a label together with the column of its `u`-image determines the label.
Only injectivity of that pairing is used, so `u` need not be a permutation. -/
private theorem card_filter_colIndex_comp_lt_and_rowIndex_eq_le (t : YoungTableau μ)
    {u : Fin μ.card → Fin μ.card}
    (hu : Function.Injective fun x => (rowIndex t x, colIndex t (u x))) (i k : ℕ) :
    (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
      ≤ min (μ.rowLen i) k := by
  refine le_min ?_ ?_
  · rw [← card_filter_rowIndex_eq t i]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  · have hinj : Set.InjOn (fun y => colIndex t (u y))
        ↑(Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hu (Prod.ext (ha.2.trans hb.2.symm) hab)
    calc (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
        = ((Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).image
            fun y => colIndex t (u y)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := by
            refine Finset.card_le_card fun j hj => ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hj
            exact Finset.mem_range.mpr hy1
      _ = k := Finset.card_range k

/-- **Summed over the rows, the labels whose `u`-image lies in the first `k` columns number
`∑ᵢ min (μ.rowLen i) k`.** No injectivity hypothesis is needed. -/
private theorem sum_card_filter_colIndex_comp_lt_and_rowIndex_eq (t : YoungTableau μ)
    (u : Equiv.Perm (Fin μ.card)) (k : ℕ) :
    ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
        (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ, min (μ.rowLen i) k := by
  have hmemS : ∀ y : Fin μ.card, rowIndex t y ∈ Finset.image (rowIndex t) Finset.univ :=
    fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y)
  have h1 : (Finset.univ.filter fun y => colIndex t (u y) < k).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
          (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowIndex t)
      (t := Finset.image (rowIndex t) Finset.univ) fun y _ => hmemS y]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.filter_filter]
  have h2 : (Finset.univ.filter fun y => colIndex t y < k).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
          (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowIndex t)
      (t := Finset.image (rowIndex t) Finset.univ) fun y _ => hmemS y]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.filter_filter]
  have h3 : (Finset.univ.filter fun y => colIndex t (u y) < k).card
      = (Finset.univ.filter fun y => colIndex t y < k).card :=
    Finset.card_equiv u fun i => by simp
  rw [← h1, h3, h2]
  exact Finset.sum_congr rfl fun i _ => card_filter_colIndex_lt_and_rowIndex_eq t i k

/-- **The counting lemma for rows and columns along a permutation.**  If the row of a label
together with the column of its `u`-image determine the label, then that pair is again a cell of
`μ`.

Both halves of the count are over the rows of `μ`: the labels whose `u`-image lies in one of the
first `k` columns number `∑ᵢ min (μ.rowLen i) k`, while row `i` can contribute at most
`min (μ.rowLen i) k` of them.  Upper bounds that add up to the total are equalities, and the case
`k = μ.rowLen i` of the resulting equality is the statement. -/
theorem colIndex_lt_rowLen_of_injective (t : YoungTableau μ) (u : Equiv.Perm (Fin μ.card))
    (hu : Function.Injective fun x => (rowIndex t x, colIndex t (u x))) (x : Fin μ.card) :
    colIndex t (u x) < μ.rowLen (rowIndex t x) := by
  have hmemS : ∀ y : Fin μ.card, rowIndex t y ∈ Finset.image (rowIndex t) Finset.univ :=
    fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y)
  -- The row-wise upper bounds add up to the total, so each is an equality.
  have hi := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      card_filter_colIndex_comp_lt_and_rowIndex_eq_le t hu i (μ.rowLen (rowIndex t x))).mp
    (sum_card_filter_colIndex_comp_lt_and_rowIndex_eq t u (μ.rowLen (rowIndex t x)))
    (rowIndex t x) (hmemS x)
  rw [min_self] at hi
  -- a subset of the row with the same cardinality is the whole row
  have hsub : (Finset.univ.filter fun y =>
        colIndex t (u y) < μ.rowLen (rowIndex t x) ∧ rowIndex t y = rowIndex t x)
      ⊆ Finset.univ.filter fun y => rowIndex t y = rowIndex t x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have hEq := Finset.eq_of_subset_of_card_le hsub
    (le_of_eq (by rw [card_filter_rowIndex_eq t (rowIndex t x), hi]))
  have hx : x ∈ Finset.univ.filter fun y =>
      colIndex t (u y) < μ.rowLen (rowIndex t x) ∧ rowIndex t y = rowIndex t x := by
    rw [hEq]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1

/-! ## Fillings injective on columns

A filling `p : Fin μ.card → ℕ` of the labels of a `μ`-tableau is *injective on columns* when the
value `p x` together with the column of `x` determines `x`.  The counting lemma
`TauCeti.YoungTableau.card_filter_lt_le_card_filter_rowIndex_lt` is that such a filling takes
small values no more often than the row index does: for every `m`, at most as many labels satisfy
`p x < m` as satisfy `rowIndex t x < m`.  The row index is itself injective on columns
(`TauCeti.YoungTableau.rowIndex_colIndex_injective`), so the bound is sharp.

Reading the labels as the cells carrying them, the filling plays the role of a row function and
the tableau that of an injection into the cells, so the lemma is the counting core
`YoungDiagram.card_filter_le_sum_take_rowLens` with the right-hand side counted back by
`TauCeti.YoungTableau.card_filter_rowIndex_lt`.
-/

/-- **A filling injective on columns takes small values no more often than the row index does.**
For every `m`, at most as many labels of a `μ`-tableau satisfy `p x < m` as lie in one of the
first `m` rows.

As `m` varies, this gives the dominance bound on the content of such a filling: the content is
dominated by the sequence of row lengths of `μ`, which is the content of the row index itself. -/
theorem card_filter_lt_le_card_filter_rowIndex_lt (t : YoungTableau μ) {p : Fin μ.card → ℕ}
    (hp : Function.Injective fun x => (p x, colIndex t x)) (m : ℕ) :
    (Finset.univ.filter fun x => p x < m).card ≤
      (Finset.univ.filter fun x => rowIndex t x < m).card := by
  rw [card_filter_rowIndex_lt]
  refine YoungDiagram.card_filter_le_sum_take_rowLens μ p
    (fun x => ((t.symm x : ↥μ.cells) : ℕ × ℕ)) (fun x => (t.symm x).property)
    (fun x y hxy => t.symm.injective (Subtype.ext hxy)) (fun x y hv hc => ?_) m
  exact hp (Prod.ext hv (by simpa only [colIndex_def] using hc))

/-! ## The row filling -/

variable {n : ℕ}

/-- **The row filling** of a `μ`-tableau whose shape has at most `n` rows: the row index of a
label, read as an element of `Fin n`.  It is injective on the columns of `t`
(`TauCeti.YoungTableau.rowIndex_colIndex_injective`), and the extreme case of the counting lemma
above: its content is the sequence of row lengths of `μ`. -/
def rowFilling (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card) : Fin n :=
  ⟨rowIndex t x, (rowIndex_lt_colLen_zero t x).trans_le hn⟩

@[simp]
theorem val_rowFilling (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card) :
    (rowFilling t hn x : ℕ) = rowIndex t x :=
  (rfl)

@[simp]
theorem rowFilling_eq_iff (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card)
    (j : Fin n) : rowFilling t hn x = j ↔ rowIndex t x = (j : ℕ) := by
  rw [Fin.ext_iff, val_rowFilling]

/-! ## Relabeling -/

/-- The tableau `t` with its labels permuted by `σ`: the cell that `t` labels `k` is labelled
`σ k` by `relabel σ t`.

Relabeling is the left action of `Equiv.Perm (Fin μ.card)` on `YoungTableau μ` recorded by
`relabel_one` and `relabel_relabel`, and it is transitive by `exists_relabel_eq`.  It is not
registered as a `MulAction` instance because `YoungTableau μ` is an abbreviation for a type of
equivalences, so such an instance would fire on equivalences at large, far outside the tableaux
it is meant for. -/
def relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) : YoungTableau μ :=
  t.trans σ

@[simp]
theorem relabel_apply (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (c : ↥μ.cells) :
    relabel σ t c = σ (t c) :=
  (rfl)

@[simp]
theorem relabel_symm_apply (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    (relabel σ t).symm k = t.symm (σ⁻¹ k) := by
  rw [relabel, Equiv.symm_trans_apply, Equiv.Perm.inv_def]

/-- Relabeling by `σ` moves the label `k` to the row that `t` gives to `σ⁻¹ k`. -/
@[simp]
theorem rowIndex_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex (relabel σ t) k = rowIndex t (σ⁻¹ k) := by
  rw [rowIndex_def, rowIndex_def, relabel_symm_apply]

/-- Relabeling by `σ` moves the label `k` to the column that `t` gives to `σ⁻¹ k`. -/
@[simp]
theorem colIndex_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex (relabel σ t) k = colIndex t (σ⁻¹ k) := by
  rw [colIndex_def, colIndex_def, relabel_symm_apply]

/-- Relabeling by `σ` moves the content of the label `σ⁻¹ k` to the label `k`. -/
@[simp]
theorem labelContent_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ)
    (k : Fin μ.card) :
    labelContent (relabel σ t) k = labelContent t (σ⁻¹ k) := by
  rw [labelContent_def, labelContent_def, relabel_symm_apply]

@[simp]
theorem relabel_one (t : YoungTableau μ) : relabel 1 t = t := by
  rw [relabel, Equiv.Perm.one_def, Equiv.trans_refl]

@[simp]
theorem relabel_relabel (σ τ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    relabel σ (relabel τ t) = relabel (σ * τ) t := by
  rw [relabel, relabel, relabel, Equiv.trans_assoc, Equiv.Perm.mul_def]

/-- The permutation of the labels carrying the tableau `t` to the tableau `t'` of the same
shape. -/
def relabelPerm (t t' : YoungTableau μ) : Equiv.Perm (Fin μ.card) :=
  t.symm.trans t'

/-- The permutation carrying `t` to `t'` sends the label `k` to the label that `t'` gives to the
cell that `t` labels `k`. -/
@[simp]
theorem relabelPerm_apply (t t' : YoungTableau μ) (k : Fin μ.card) :
    relabelPerm t t' k = t' (t.symm k) := by
  rw [relabelPerm, Equiv.trans_apply]

@[simp]
theorem relabel_relabelPerm (t t' : YoungTableau μ) : relabel (relabelPerm t t') t = t' := by
  rw [relabel, relabelPerm, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- Reversing the direction of a tableau relabeling inverts the relabeling permutation. -/
@[simp]
theorem relabelPerm_inv (t t' : YoungTableau μ) : (relabelPerm t t')⁻¹ = relabelPerm t' t := by
  symm
  apply eq_inv_of_mul_eq_one_left
  refine Equiv.ext fun k => ?_
  simp only [Equiv.Perm.mul_apply, relabelPerm_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Equiv.Perm.one_apply]

/-- Relabeling permutations compose: carrying `t` to `u` and then `u` to `v` carries `t` to `v`. -/
@[simp]
theorem relabelPerm_mul_relabelPerm (t u v : YoungTableau μ) :
    relabelPerm u v * relabelPerm t u = relabelPerm t v :=
  Equiv.ext fun k => by simp

/-- The permutation carrying `t` to the relabeling `σu` is `σ` after the one carrying `t` to
`u`. -/
@[simp]
theorem relabelPerm_relabel (σ : Equiv.Perm (Fin μ.card)) (t u : YoungTableau μ) :
    relabelPerm t (relabel σ u) = σ * relabelPerm t u :=
  Equiv.ext fun k => by simp

/-- The permutation carrying `t` to the tableau `e.trans t`, obtained by first permuting the cells
by `e`, is `e` transported to the labels by `t`. -/
@[simp]
theorem relabelPerm_trans (e : Equiv.Perm μ.cells) (t : YoungTableau μ) :
    relabelPerm t (e.trans t) = t.permCongr e :=
  Equiv.ext fun k => by simp

-- Not a `simp` lemma: `relabelPerm_apply` rewrites its left-hand side first.
/-- The relabeling carrying `t` to `t'` sends each label to a label in the same row of `t'` as
the original label occupies in `t`. -/
theorem rowIndex_relabelPerm (t t' : YoungTableau μ) (k : Fin μ.card) :
    rowIndex t' (relabelPerm t t' k) = rowIndex t k := by
  rw [relabelPerm_apply, rowIndex_apply, rowIndex_def]

/-- Any two tableaux of the same shape differ by a relabeling. -/
theorem exists_relabel_eq (t t' : YoungTableau μ) : ∃ σ, relabel σ t = t' :=
  ⟨relabelPerm t t', relabel_relabelPerm t t'⟩

/-! ## Counting the labels of a tableau by row -/

section RowCount

open Finset

/-- The number of labels below `m` that the `μ`-tableau `t` places in one of its first `i + 1`
rows.  It depends on `t` only through the rows of its labels (`rowCount_congr`), that is, through
its tabloid. -/
def rowCount (t : YoungTableau μ) (m i : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin μ.card ↦ (k : ℕ) < m ∧ rowIndex t k ≤ i).card

theorem rowCount_def (t : YoungTableau μ) (m i : ℕ) :
    rowCount t m i =
      (Finset.univ.filter fun k : Fin μ.card ↦ (k : ℕ) < m ∧ rowIndex t k ≤ i).card := by
  rw [rowCount]

theorem rowCount_congr {t u : YoungTableau μ} (h : rowIndex t = rowIndex u) (m i : ℕ) :
    rowCount t m i = rowCount u m i := by
  rw [rowCount, rowCount, h]

/-- Passing from the labels below `k` to the labels below `k + 1` adds the label `k` itself. -/
theorem rowCount_succ (t : YoungTableau μ) (k : Fin μ.card) (i : ℕ) :
    rowCount t ((k : ℕ) + 1) i = rowCount t (k : ℕ) i + if rowIndex t k ≤ i then 1 else 0 := by
  classical
  have hsingle : (if rowIndex t k ≤ i then 1 else 0) =
      ∑ x : Fin μ.card, if x = k then (if rowIndex t x ≤ i then 1 else 0) else 0 := by
    simp
  rw [rowCount, rowCount, Finset.card_filter, Finset.card_filter, hsingle,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases lt_trichotomy (x : ℕ) (k : ℕ) with h | h | h
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne
    simp [h, Nat.lt_succ_of_lt h, hx]
  · have hx : x = k := Fin.ext h
    subst hx
    simp
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne'
    simp [Nat.not_lt.mpr h.le, Nat.not_lt.mpr h, hx]

/-- **The counts determine the rows.**  A tableau puts a label in the first row for which the
count jumps. -/
theorem rowIndex_eq_of_rowCount_eq {t u : YoungTableau μ}
    (h : ∀ m ≤ μ.card, ∀ i < μ.colLen 0, rowCount t m i = rowCount u m i) :
    rowIndex t = rowIndex u := by
  funext k
  have key : ∀ i < μ.colLen 0, (rowIndex t k ≤ i ↔ rowIndex u k ≤ i) := by
    intro i hi
    have h1 := h ((k : ℕ) + 1) k.isLt i hi
    rw [rowCount_succ, rowCount_succ, h (k : ℕ) k.isLt.le i hi] at h1
    have h2 : (if rowIndex t k ≤ i then 1 else 0) = if rowIndex u k ≤ i then (1 : ℕ) else 0 :=
      Nat.add_left_cancel h1
    constructor
    · intro hp
      by_contra hq
      rw [ite_eq_left hp, ite_eq_right hq] at h2
      exact absurd h2 one_ne_zero
    · intro hq
      by_contra hp
      rw [ite_eq_right hp, ite_eq_left hq] at h2
      exact absurd h2 zero_ne_one
  exact le_antisymm ((key (rowIndex u k) (rowIndex_lt_colLen_zero u k)).mpr le_rfl)
    ((key (rowIndex t k) (rowIndex_lt_colLen_zero t k)).mp le_rfl)

/-! ## The dominance order on tabloids -/

/-- **The dominance order on tabloids.** The tabloid of `t` dominates the tabloid of `u` when, for
every `m` and `i`, the labels below `m` that `t` puts in its first `i + 1` rows are at least as
many as those that `u` does. -/
def TabloidDominates (t u : YoungTableau μ) : Prop :=
  ∀ m i : ℕ, rowCount u m i ≤ rowCount t m i

theorem tabloidDominates_iff {t u : YoungTableau μ} :
    TabloidDominates t u ↔ ∀ m i, rowCount u m i ≤ rowCount t m i := by
  rw [TabloidDominates]

theorem tabloidDominates_refl (t : YoungTableau μ) : TabloidDominates t t := fun _ _ ↦ le_rfl

theorem TabloidDominates.trans {t u v : YoungTableau μ} (h : TabloidDominates t u)
    (h' : TabloidDominates u v) : TabloidDominates t v := fun m i ↦ (h' m i).trans (h m i)

/-- At most `m` labels lie below `m`, and at most `μ₀ + ⋯ + μᵢ` lie in the first `i + 1` rows. -/
theorem rowCount_le_min (t : YoungTableau μ) (m i : ℕ) :
    rowCount t m i ≤ min m (μ.rowLens.take (i + 1)).sum := by
  rw [rowCount_def]
  refine le_min ?_ ?_
  · calc (univ.filter fun x : Fin μ.card => (x : ℕ) < m ∧ rowIndex t x ≤ i).card
        ≤ (univ.filter fun x : Fin μ.card => (x : ℕ) < m).card :=
          card_le_card fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx.1
      _ ≤ m := Fin.card_filter_val_lt.trans_le (min_le_right _ _)
  · rw [← card_filter_rowIndex_lt t (i + 1)]
    exact card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact Nat.lt_succ_of_le hx.2

/-- When the rows of the labels of `t` increase with the labels, the first `i + 1` rows of `t`
carry exactly the labels below `μ₀ + ⋯ + μᵢ`, so `t` has as many labels below `m` in its first
`i + 1` rows as possible. -/
theorem rowCount_eq_min_of_monotone {t : YoungTableau μ} (ht : Monotone (rowIndex t)) (m i : ℕ) :
    rowCount t m i = min m (μ.rowLens.take (i + 1)).sum := by
  have hcard := card_filter_rowIndex_lt t (i + 1)
  set N := (μ.rowLens.take (i + 1)).sum
  have hiff (x : Fin μ.card) : rowIndex t x < i + 1 ↔ (x : ℕ) < N := by
    constructor
    · -- every label up to `x` lies in the first `i + 1` rows
      intro hx
      have hsub : Iic x ⊆ univ.filter fun y => rowIndex t y < i + 1 := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, (ht (mem_Iic.mp hy)).trans_lt hx⟩
      have := card_le_card hsub
      rw [Fin.card_Iic, hcard] at this
      omega
    · -- otherwise every label in the first `i + 1` rows is below `x`
      intro hx
      by_contra hr
      have hsub : (univ.filter fun y => rowIndex t y < i + 1) ⊆ Iio x := fun y hy => by
        rw [mem_filter] at hy
        exact mem_Iio.mpr (lt_of_not_ge fun hxy => hr ((ht hxy).trans_lt hy.2))
      have := card_le_card hsub
      rw [Fin.card_Iio, hcard] at this
      omega
  have hN : N ≤ μ.card := by
    rw [← hcard]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [rowCount_def, filter_congr fun x _ => and_congr_right' (Nat.lt_succ_iff.symm.trans (hiff x))]
  simp only [← lt_min_iff]
  rw [Fin.card_filter_val_lt]
  omega

/-- Relabelling by the transposition of `a` and `a + 1` does not change the counts below any
cutoff other than `a + 1`. -/
theorem rowCount_relabel_swap_of_ne (t : YoungTableau μ) {a : ℕ} (ha : a + 1 < μ.card) {m : ℕ}
    (hm : m ≠ a + 1) (i : ℕ) :
    rowCount (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) m i = rowCount t m i := by
  rw [rowCount_def, rowCount_def]
  refine card_equiv (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) fun x => ?_
  simp only [mem_filter, mem_univ, true_and, rowIndex_relabel, Equiv.swap_inv]
  refine and_congr_left' ?_
  rcases eq_or_ne x ⟨a, by omega⟩ with rfl | hx
  · rw [Equiv.swap_apply_left]
    simp only
    omega
  rcases eq_or_ne x ⟨a + 1, ha⟩ with rfl | hx'
  · rw [Equiv.swap_apply_right]
    simp only
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx']

/-- If the label `a` lies in a row weakly above the label `a + 1`, exchanging them does not
increase any row count: `t` dominates the exchanged tableau. -/
theorem tabloidDominates_relabel_swap (t : YoungTableau μ) {a : ℕ} (ha : a + 1 < μ.card)
    (h : rowIndex t ⟨a, by omega⟩ ≤ rowIndex t ⟨a + 1, ha⟩) :
    TabloidDominates t (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) := by
  refine tabloidDominates_iff.mpr fun m i => ?_
  rcases eq_or_ne m (a + 1) with rfl | hm
  · have h₁ := rowCount_succ (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) ⟨a, by omega⟩ i
    have h₂ := rowCount_succ t ⟨a, by omega⟩ i
    simp only [rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left] at h₁ h₂
    rw [h₁, h₂, rowCount_relabel_swap_of_ne t ha (by omega)]
    gcongr
    split_ifs <;> omega
  · exact (rowCount_relabel_swap_of_ne t ha hm i).le

/-- If the larger of two consecutive labels in `S` lies weakly above the smaller one,
exchanging those labels in `U` cannot make it dominate `S` unless it already did. -/
theorem tabloidDominates_of_relabel_swap {S U : YoungTableau μ} {k : ℕ} (hk : k + 1 < μ.card)
    (hs : rowIndex S ⟨k + 1, hk⟩ ≤ rowIndex S ⟨k, by omega⟩)
    (hu : TabloidDominates (relabel (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) U) S) :
    TabloidDominates U S := by
  rw [tabloidDominates_iff] at hu ⊢
  intro m i
  have h (r : ℕ) (hr : r ≠ k + 1) :
      rowCount S r i ≤ rowCount U r i := by
    simpa only [rowCount_relabel_swap_of_ne _ hk hr] using hu r i
  by_cases hm : m = k + 1
  · subst m
    -- If the smaller label contributes to the count in S, both labels contribute.
    have h₀ := h k (by omega)
    have h₂ := h (k + 2) (by omega)
    have step (T : YoungTableau μ) := rowCount_succ T ⟨k, by omega⟩ i
    have next (T : YoungTableau μ) := rowCount_succ T ⟨k + 1, hk⟩ i
    simp only at step next
    rw [next, next, step, step] at h₂
    rw [step, step]
    split_ifs at * <;> omega
  · exact h m hm

/-- Two tableaux of the same shape whose rows both increase with the labels have the same rows:
both put the labels below `μ₀ + ⋯ + μᵢ` in their first `i + 1` rows. -/
theorem rowIndex_eq_of_monotone {t u : YoungTableau μ} (ht : Monotone (rowIndex t))
    (hu : Monotone (rowIndex u)) : rowIndex t = rowIndex u :=
  rowIndex_eq_of_rowCount_eq fun m _ i _ => by
    rw [rowCount_eq_min_of_monotone ht, rowCount_eq_min_of_monotone hu]

end RowCount

/-! ## Transposition -/

/-- The **transpose** of a `μ`-tableau: the `μᵗ`-tableau giving the cell `(j, i)` the label
that `t` gives to the cell `(i, j)`, read in `Fin μᵗ.card` through
`YoungDiagram.card_transpose`.  Rows and columns are exchanged: the label `k` lies in row `i` of
`transpose t` exactly when it lies in column `i` of `t` (`rowIndex_transpose`,
`colIndex_transpose`). -/
def transpose (t : YoungTableau μ) : YoungTableau μ.transpose :=
  μ.transposeCellsEquiv.trans (t.trans (finCongr (YoungDiagram.card_transpose μ).symm))

@[simp]
theorem transpose_apply (t : YoungTableau μ) (c : ↥μ.transpose.cells) :
    transpose t c = Fin.cast (YoungDiagram.card_transpose μ).symm (t (μ.transposeCellsEquiv c)) :=
  (rfl)

/-- Two entries of the transpose compare as the entries in the reflected cells. -/
theorem transpose_apply_lt_transpose_apply_iff (t : YoungTableau μ) {c d : ↥μ.transpose.cells} :
    transpose t c < transpose t d ↔
      t ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩ <
        t ⟨d.val.swap, YoungDiagram.mem_transpose.mp d.property⟩ := by
  simp only [transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Fin.cast_lt_cast]

@[simp]
theorem transpose_symm_apply (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    (transpose t).symm k =
      μ.transposeCellsEquiv.symm (t.symm (Fin.cast (YoungDiagram.card_transpose μ) k)) :=
  (rfl)

/-- The row of a label in the transposed tableau is its column in the original one. -/
@[simp]
theorem rowIndex_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    rowIndex (transpose t) k = colIndex t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [rowIndex_def, colIndex_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, Prod.fst_swap]

/-- The column of a label in the transposed tableau is its row in the original one. -/
@[simp]
theorem colIndex_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    colIndex (transpose t) k = rowIndex t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [rowIndex_def, colIndex_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, Prod.snd_swap]

/-- Two transposed tableaux put every label in the same row exactly when the original tableaux put
every label in the same column. -/
theorem rowIndex_transpose_eq_iff {t u : YoungTableau μ} :
    rowIndex (transpose t) = rowIndex (transpose u) ↔ colIndex t = colIndex u := by
  rw [funext_iff, funext_iff, (finCongr (YoungDiagram.card_transpose μ)).forall_congr_left]
  simp

/-- Two transposed tableaux put every label in the same column exactly when the original tableaux
put every label in the same row. -/
theorem colIndex_transpose_eq_iff {t u : YoungTableau μ} :
    colIndex (transpose t) = colIndex (transpose u) ↔ rowIndex t = rowIndex u := by
  rw [funext_iff, funext_iff, (finCongr (YoungDiagram.card_transpose μ)).forall_congr_left]
  simp

/-- Transposing a tableau negates the content of each label. -/
@[simp]
theorem labelContent_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    labelContent (transpose t) k =
      -labelContent t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [labelContent_def, labelContent_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, YoungDiagram.cellContent_swap]

/-- Transposing a tableau twice gives back its labels: the cell `c` of `μᵗᵗ = μ` carries the
label that `t` gives it. -/
theorem transpose_transpose_apply_val (t : YoungTableau μ) (c : ↥μ.transpose.transpose.cells) :
    (transpose (transpose t) c : ℕ) = t ⟨c, by simpa using c.property⟩ := by
  simp only [transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap_swap,
    Fin.val_cast]

/-- Distinct tableaux have distinct transposes. -/
theorem transpose_injective : Function.Injective (transpose (μ := μ)) := fun t t' h =>
  Equiv.ext fun c => by
    simpa using congr($h (μ.transposeCellsEquiv.symm c))

/-- Transposition commutes with relabeling, the permutation of the labels being read in
`Fin μᵗ.card`. -/
theorem transpose_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    transpose (relabel σ t) =
      relabel ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ) (transpose t) :=
  Equiv.ext fun c => by simp

/-- The permutation carrying `tᵗ` to `uᵗ` is the one carrying `t` to `u`, read on the labels of
the transposed diagram. -/
@[simp]
theorem relabelPerm_transpose (t u : YoungTableau μ) :
    relabelPerm (transpose t) (transpose u) =
      (finCongr (YoungDiagram.card_transpose μ).symm).permCongr (relabelPerm t u) :=
  Equiv.ext fun k => by simp

/-- Every Young diagram carries a tableau: enumerating its cells is one.

This is a theorem rather than a `Nonempty` instance because `YoungTableau μ` is an abbreviation
for a type of equivalences, so an instance would fire on equivalences at large. -/
theorem nonempty (μ : YoungDiagram) : Nonempty (YoungTableau μ) :=
  ⟨μ.cells.equivFin⟩

/-- Every tableau of the transposed shape is the transpose of a tableau. -/
theorem transpose_surjective : Function.Surjective (transpose (μ := μ)) := fun v => by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  obtain ⟨σ, rfl⟩ := exists_relabel_eq (transpose t) v
  refine ⟨relabel ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr.symm σ) t, ?_⟩
  rw [transpose_relabel, Equiv.apply_symm_apply]

end YoungTableau

end TauCeti
