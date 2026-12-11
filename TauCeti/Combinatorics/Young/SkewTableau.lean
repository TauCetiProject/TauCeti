/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Combinatorics.Young.Sublevel
public import TauCeti.Data.List.Range

/-!
# Skew semistandard Young tableaux

For Young diagrams `λ ≤ ν`, a **semistandard tableau of skew shape `ν / λ`** fills the cells of `ν`
that do not lie in `λ` with natural numbers, weakly increasing along each row and strictly
increasing down each column. Skew tableaux index the monomials of skew Schur polynomials, and the
Littlewood–Richardson coefficients, which expand a product of Schur polynomials in Schur
polynomials, count the skew tableaux of prescribed content whose reading word is a lattice word.

As for Mathlib's `SemistandardYoungTableau`, a tableau is a function `ℕ → ℕ → ℕ`, required to vanish
off the skew cells, so that it is determined by its entries on those cells
(`TauCeti.SkewSemistandardYoungTableau.ext`). Containment `λ ≤ ν` is part of the data: there are no
skew tableaux of shape `ν / λ` unless `λ ≤ ν`. The straight shapes `ν / ⊥` are exactly Mathlib's
semistandard tableaux of shape `ν` (`TauCeti.SkewSemistandardYoungTableau.botEquiv`).
Bounding the entries gives the finite type `TauCeti.BoundedSkewSSYT`, with alphabet enlargement
and a straight-shape equivalence to `TauCeti.BoundedSSYT`.

The **reading word** of a skew tableau lists its entries row by row from the top, each row from
right to left. It contains each letter as often as the tableau does
(`TauCeti.SkewSemistandardYoungTableau.count_readingWord`), and it is the word on which the ballot
condition defining a Littlewood–Richardson tableau is imposed.

A row of a skew tableau is weakly increasing, so it is the sorted list of its entries: it is
determined by the number `T.rowCount i k` of entries `k` in each row `i`
(`TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq`). Conversely, prescribed row counts
satisfying a column condition on their partial sums are the row counts of a skew tableau
(`TauCeti.SkewSemistandardYoungTableau.ofRowCount`).

A skew tableau in the letters `{0, …, d + e - 1}` **splits at the letter `d`**: the cells of the
inner diagram together with the skew cells carrying a letter below `d` form an intermediate diagram
`ν` (`TauCeti.SkewSemistandardYoungTableau.splitShape`), and the tableau is a tableau of shape
`ν / inner` in `d` letters glued to a tableau of shape `outer / ν` in `e` letters
(`TauCeti.BoundedSkewSSYT.splitEquiv`). A sum over tableaux therefore splits into a sum over the
intermediate diagrams (`TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc`); this is what splits a skew Schur
polynomial over two alphabets.

Erasing the largest letter is the skew form of the branching of tableaux. In a skew tableau of
shape `ν / λ` in the letters `{0, …, n}`, the cells of `λ` together with the cells carrying a letter
below `n` form a diagram `κ` with `λ ≤ κ` and `ν / κ` a horizontal strip
(`TauCeti.BoundedSkewSSYT.interlacedBy_restrictShape`), and what remains is a skew tableau of shape
`κ / λ` in the letters `{0, …, n - 1}`. Conversely, filling a horizontal strip with the letter `n`
extends such a tableau (`TauCeti.BoundedSkewSSYT.fiberEquiv`). This follows the straight-shape
branching bijection `TauCeti.BoundedSSYT.fiberEquiv`, whose sub-shape now also contains `λ`.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau λ ν`: the semistandard tableaux of skew shape `ν / λ`.
* `TauCeti.SkewSemistandardYoungTableau.content`: how often each natural number occurs as an entry.
* `TauCeti.SkewSemistandardYoungTableau.rowReadingWord`: the entries of one row, right to left.
* `TauCeti.SkewSemistandardYoungTableau.readingWord`: the rows read from top to bottom, each from
  right to left.
* `TauCeti.SkewSemistandardYoungTableau.rowCount`: the number of entries `k` in row `i`.
* `TauCeti.SkewSemistandardYoungTableau.ofRowCount`: the skew tableau with prescribed row counts.
* `TauCeti.SkewSemistandardYoungTableau.botEquiv`: the skew tableaux of shape `ν / ⊥` are the
  semistandard tableaux of shape `ν`.
* `TauCeti.IsSemistandardFilling`: a filling of a finite set of cells weakly increasing along
  each row and strictly increasing down each column.
* `TauCeti.BoundedSkewSSYT.equivFilling`: the bounded skew tableaux of shape `ν / λ` are the
  semistandard fillings of the skew cells.
* `TauCeti.SkewSemistandardYoungTableau.splitShape`: the cells in the inner diagram or carrying a
  letter below `d`.
* `TauCeti.BoundedSkewSSYT.lowerPart`, `TauCeti.BoundedSkewSSYT.upperPart`,
  `TauCeti.BoundedSkewSSYT.glue`: the two parts of a tableau split at `d`, and the gluing of two
  tableaux along `d`.
* `TauCeti.BoundedSkewSSYT.restrictShape`, `TauCeti.BoundedSkewSSYT.restrict`,
  `TauCeti.BoundedSkewSSYT.extend`: erasing the largest letter of a bounded skew tableau, and
  putting it back on a horizontal strip.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.sum_content`: the content of a tableau of shape `ν / λ`
  adds up to the number `|ν| - |λ|` of skew cells.
* `TauCeti.SkewSemistandardYoungTableau.count_readingWord`: the reading word has the content of the
  tableau.
* `TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq`: a skew tableau is determined by its
  row counts.
* `TauCeti.SkewSemistandardYoungTableau.rowLen_add_sum_range_rowCount_succ_le`: column strictness
  as an inequality between partial sums of row counts.
* `TauCeti.SkewSemistandardYoungTableau.content_botEquiv`: the identification of straight skew
  tableaux with semistandard tableaux preserves the content.
* `TauCeti.BoundedSkewSSYT.splitEquiv`: the tableaux in `d + e` letters with a given split shape
  `ν` are the pairs of tableaux of shapes `ν / inner` in `d` letters and `outer / ν` in `e` letters.
* `TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc`: the resulting decomposition of a sum over tableaux.
* `TauCeti.BoundedSkewSSYT.fiberEquiv`, `TauCeti.BoundedSkewSSYT.sum_eq_sum_interlacingShapes`:
  the skew tableaux in the letters `{0, …, n}` are the skew tableaux in `{0, …, n - 1}` on the
  shapes interlacing the outer diagram.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.10.
-/

public section

namespace TauCeti

/-- A **semistandard Young tableau of skew shape `outer / inner`**: a filling of the cells of
`outer` outside `inner` by natural numbers, weakly increasing along each row and strictly increasing
down each column. It is stored as a function `ℕ → ℕ → ℕ` vanishing off those cells, and it carries
the containment `inner ≤ outer`, so there are no tableaux of shape `outer / inner` otherwise. -/
structure SkewSemistandardYoungTableau (inner outer : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- The inner diagram is contained in the outer one. -/
  le : inner ≤ outer
  /-- The entries in each row of the skew shape are weakly increasing, from left to right. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
    entry i j₁ ≤ entry i j₂
  /-- The entries in each column of the skew shape are strictly increasing, from top to bottom. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₁ j < entry i₂ j
  /-- `entry` vanishes on the cells of the inner diagram. -/
  zeros_inner' : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = 0
  /-- `entry` vanishes off the outer diagram. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = 0

namespace SkewSemistandardYoungTableau

variable {inner outer : YoungDiagram}

instance instFunLike : FunLike (SkewSemistandardYoungTableau inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

/-- The `entry` field of a skew tableau is its coercion to a function. -/
@[simp]
theorem entry_eq_coe (T : SkewSemistandardYoungTableau inner outer) : T.entry = ⇑T :=
  rfl

/-- Two skew tableaux of the same shape with the same entries are equal. -/
@[ext]
theorem ext {T T' : SkewSemistandardYoungTableau inner outer} (h : ∀ i j, T i j = T' i j) :
    T = T' :=
  DFunLike.ext T T' fun i => funext (h i)

/-- The entries of a skew tableau are weakly increasing along each row, up to the outer diagram. -/
theorem row_weak (T : SkewSemistandardYoungTableau inner outer) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (h₂ : (i, j₂) ∈ outer) : T i j₁ ≤ T i j₂ := by
  by_cases h₁ : (i, j₁) ∈ inner
  · exact (T.zeros_inner' h₁).le.trans (Nat.zero_le _)
  · exact T.row_weak' hj h₁ h₂

/-- The entries of a skew tableau are weakly increasing along each row of the skew shape, stated
for weakly ordered columns. -/
theorem row_weak_of_le (T : SkewSemistandardYoungTableau inner outer) {i j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (h₂ : (i, j₂) ∈ outer) : T i j₁ ≤ T i j₂ := by
  rcases hj.eq_or_lt with rfl | hj
  · exact le_rfl
  · exact T.row_weak hj h₂

/-- The entries of a skew tableau are strictly increasing down each column of the skew shape. -/
theorem col_strict (T : SkewSemistandardYoungTableau inner outer) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₁ : (i₁, j) ∉ inner) (h₂ : (i₂, j) ∈ outer) : T i₁ j < T i₂ j :=
  T.col_strict' hi h₁ h₂

/-- The entries of a skew tableau increase weakly in the product order on cells, up to a cell of
the outer diagram. Cells of the inner diagram carry `0` and need no separate hypothesis. -/
theorem entry_le_of_le (T : SkewSemistandardYoungTableau inner outer) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hc : (i₂, j₂) ∈ outer) : T i₁ j₁ ≤ T i₂ j₂ := by
  by_cases h₁ : (i₁, j₁) ∈ inner
  · exact (T.zeros_inner' h₁).le.trans (Nat.zero_le _)
  refine (T.row_weak_of_le hj (outer.up_left_mem hi le_rfl hc)).trans ?_
  rcases hi.eq_or_lt with rfl | hi
  · exact le_rfl
  · exact (T.col_strict hi (fun h => h₁ (inner.up_left_mem le_rfl hj h)) hc).le

/-- A skew tableau vanishes on the cells of the inner diagram. -/
theorem zeros_of_mem_inner (T : SkewSemistandardYoungTableau inner outer) {i j : ℕ}
    (h : (i, j) ∈ inner) : T i j = 0 :=
  T.zeros_inner' h

/-- A skew tableau vanishes off the outer diagram. -/
theorem zeros (T : SkewSemistandardYoungTableau inner outer) {i j : ℕ} (h : (i, j) ∉ outer) :
    T i j = 0 :=
  T.zeros' h

/-- A skew tableau vanishes off its skew cells. -/
theorem zeros_of_notMem_sdiff (T : SkewSemistandardYoungTableau inner outer) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = 0 := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, not_and_not_right] at h
  by_cases ho : (i, j) ∈ outer
  · exact T.zeros_of_mem_inner (h ho)
  · exact T.zeros ho

/-! ### Content -/

/-- The content, or weight, of a skew tableau: `content T k` is the number of skew cells whose
entry is `k`. -/
noncomputable def content (T : SkewSemistandardYoungTableau inner outer) : ℕ →₀ ℕ :=
  ((outer.cells \ inner.cells).val.map fun c => T c.1 c.2).toFinsupp

/-- The content of a skew tableau counts the skew cells carrying a given entry. -/
theorem content_apply (T : SkewSemistandardYoungTableau inner outer) (k : ℕ) :
    T.content k = ((outer.cells \ inner.cells).filter fun c => T c.1 c.2 = k).card := by
  rw [content, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- **The content of a skew tableau adds up to the number of skew cells**, `|outer| - |inner|`. -/
theorem sum_content (T : SkewSemistandardYoungTableau inner outer) :
    (T.content.sum fun _ m => m) = outer.card - inner.card := by
  refine (Finsupp.card_toMultiset T.content).symm.trans ?_
  rw [content, Multiset.toFinsupp_toMultiset, Multiset.card_map, ← Finset.card_def,
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr T.le)]

/-- When the content of a skew tableau is bounded by the row lengths of `ν`, every entry is a row
of `ν`: the letter of a skew cell has positive content. -/
theorem apply_lt_colLen_zero_of_content_le (T : SkewSemistandardYoungTableau inner outer)
    {ν : YoungDiagram} (h : ∀ k, T.content k ≤ ν.rowLen k) {i j : ℕ}
    (hi : inner.rowLen i ≤ j) (ho : j < outer.rowLen i) : T i j < ν.colLen 0 := by
  have hpos : 0 < T.content (T i j) := by
    rw [content_apply]
    refine Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
    exact ⟨ho, hi⟩
  exact YoungDiagram.lt_colLen_zero_of_mem (j := 0)
    (YoungDiagram.mem_iff_lt_rowLen.mpr (hpos.trans_le (h _)))

/-! ### The reading word -/

/-- The entries of row `i` of a skew tableau, read from right to left. -/
def rowReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) : List ℕ :=
  ((List.range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i)).reverse

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.rowReadingWord`. -/
theorem rowReadingWord_def (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    T.rowReadingWord i =
      ((List.range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i)).reverse :=
  (rfl)

/-- The letters of a row of the reading word are the entries of that row of the skew shape. -/
theorem mem_rowReadingWord (T : SkewSemistandardYoungTableau inner outer) {i k : ℕ} :
    k ∈ T.rowReadingWord i ↔ ∃ j, (i, j) ∉ inner ∧ (i, j) ∈ outer ∧ T i j = k := by
  simp only [rowReadingWord_def, List.mem_reverse, List.mem_map, List.mem_range'_1,
    YoungDiagram.mem_iff_lt_rowLen, not_lt]
  exact exists_congr fun j => by omega

/-- A nonempty row of the skew shape is read starting from its last entry, the entry in column
`outer.rowLen i - 1`. -/
theorem rowReadingWord_eq_cons (T : SkewSemistandardYoungTableau inner outer) {i : ℕ}
    (h : inner.rowLen i < outer.rowLen i) :
    ∃ t, T.rowReadingWord i = T i (outer.rowLen i - 1) :: t := by
  obtain ⟨n, hn⟩ : ∃ n, outer.rowLen i - inner.rowLen i = n + 1 :=
    ⟨outer.rowLen i - inner.rowLen i - 1, by omega⟩
  refine ⟨((List.range' (inner.rowLen i) n).map (T i)).reverse, ?_⟩
  rw [rowReadingWord_def, hn, List.range'_concat, List.map_append, List.reverse_append]
  have hlast : inner.rowLen i + 1 * n = outer.rowLen i - 1 := by omega
  simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  rw [hlast]

/-- The **reading word** of a skew tableau: its rows read from top to bottom, each from right to
left. -/
def readingWord (T : SkewSemistandardYoungTableau inner outer) : List ℕ :=
  (List.range (outer.colLen 0)).flatMap T.rowReadingWord

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.readingWord`. -/
theorem readingWord_def (T : SkewSemistandardYoungTableau inner outer) :
    T.readingWord = (List.range (outer.colLen 0)).flatMap T.rowReadingWord :=
  (rfl)

/-- The rows above row `i`, followed by the first letter read in row `i`, form a prefix of the
reading word. -/
theorem flatMap_range_append_prefix_readingWord (T : SkewSemistandardYoungTableau inner outer)
    {i : ℕ} (h : inner.rowLen i < outer.rowLen i) :
    (List.range i).flatMap T.rowReadingWord ++ [T i (outer.rowLen i - 1)] <+: T.readingWord := by
  have hi : i + 1 ≤ outer.colLen 0 := by
    have := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_one_lt_of_lt h)
    exact YoungDiagram.lt_colLen_zero_of_mem this
  obtain ⟨t, ht⟩ := T.rowReadingWord_eq_cons h
  rw [readingWord_def, ← Nat.add_sub_cancel' hi, List.range_add, List.flatMap_append,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, ht, List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr (by simp)

section RowCount

open Finset

/-! ### Row counts -/

/-- The number of entries `k` in row `i` of a skew tableau. -/
def rowCount (T : SkewSemistandardYoungTableau inner outer) (i k : ℕ) : ℕ :=
  #{j ∈ Ico (inner.rowLen i) (outer.rowLen i) | T i j = k}

theorem rowCount_def (T : SkewSemistandardYoungTableau inner outer) (i k : ℕ) :
    T.rowCount i k = #{j ∈ Ico (inner.rowLen i) (outer.rowLen i) | T i j = k} :=
  (rfl)

/-- A row past the last row of the outer diagram is empty. -/
theorem rowCount_eq_zero_of_colLen_le (T : SkewSemistandardYoungTableau inner outer) {i : ℕ}
    (hi : outer.colLen 0 ≤ i) (k : ℕ) : T.rowCount i k = 0 := by
  simp [rowCount, YoungDiagram.rowLen_eq_zero_iff.mpr hi]

/-- Summing the row counts over the letters below `x` counts the entries smaller than `x`. -/
theorem sum_range_rowCount (T : SkewSemistandardYoungTableau inner outer) (i x : ℕ) :
    ∑ k ∈ range x, T.rowCount i k =
      #{j ∈ Ico (inner.rowLen i) (outer.rowLen i) | T i j < x} := by
  rw [card_eq_sum_card_fiberwise (f := T i) (t := range x)
    fun j hj => mem_range.mpr (mem_filter.mp hj).2]
  refine sum_congr rfl fun k hk => ?_
  rw [rowCount, filter_filter]
  exact congrArg card <| filter_congr fun j _ =>
    ⟨fun h => ⟨h ▸ mem_range.mp hk, h⟩, fun h => h.2⟩

/-- **A row of a skew tableau is determined by its counts**: the entry in column `j` is smaller
than `x` exactly when `j` lies among the first `∑_{k < x} rowCount i k` cells of the row. -/
theorem apply_lt_iff (T : SkewSemistandardYoungTableau inner outer) {i j x : ℕ}
    (hi : inner.rowLen i ≤ j) (ho : j < outer.rowLen i) :
    T i j < x ↔ j - inner.rowLen i < ∑ k ∈ range x, T.rowCount i k := by
  have hout : (i, j) ∈ outer := YoungDiagram.mem_iff_lt_rowLen.mpr ho
  rw [sum_range_rowCount]
  constructor
  · intro h
    have hsub : Ico (inner.rowLen i) (j + 1) ⊆
        {j' ∈ Ico (inner.rowLen i) (outer.rowLen i) | T i j' < x} := by
      intro j' hj'
      rw [mem_Ico] at hj'
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj'.1, by omega⟩,
        (T.row_weak_of_le (by omega) hout).trans_lt h⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  · intro h
    by_contra hx
    have hsub : {j' ∈ Ico (inner.rowLen i) (outer.rowLen i) | T i j' < x} ⊆
        Ico (inner.rowLen i) j := by
      intro j' hj'
      rw [mem_filter, mem_Ico] at hj'
      refine mem_Ico.mpr ⟨hj'.1.1, not_le.mp fun hj => ?_⟩
      exact hx ((T.row_weak_of_le hj
        (YoungDiagram.mem_iff_lt_rowLen.mpr hj'.1.2)).trans_lt hj'.2)
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega

/-- The counts of the letters below `x` in a row add up to at most the length of the row. -/
theorem sum_range_rowCount_le (T : SkewSemistandardYoungTableau inner outer) (i x : ℕ) :
    ∑ k ∈ range x, T.rowCount i k ≤ outer.rowLen i - inner.rowLen i := by
  rw [sum_range_rowCount, ← Nat.card_Ico]
  exact card_filter_le _ _

/-- When every entry of a row is smaller than `x`, the counts of the letters below `x` add up to
the length of the row. -/
theorem sum_range_rowCount_of_forall_lt (T : SkewSemistandardYoungTableau inner outer) {i x : ℕ}
    (h : ∀ j, inner.rowLen i ≤ j → j < outer.rowLen i → T i j < x) :
    ∑ k ∈ range x, T.rowCount i k = outer.rowLen i - inner.rowLen i := by
  rw [sum_range_rowCount, filter_true_of_mem fun j hj => h j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2,
    Nat.card_Ico]

/-- **The column sums of the row counts are the content.** -/
theorem sum_range_rowCount_eq_content (T : SkewSemistandardYoungTableau inner outer) (k : ℕ)
    {N : ℕ} (hN : outer.colLen 0 ≤ N) : ∑ i ∈ range N, T.rowCount i k = T.content k := by
  have hsdiff : (outer.cells \ inner.cells).filter (fun c => T c.1 c.2 = k) =
      outer.cells.filter fun c => c ∉ inner ∧ T c.1 c.2 = k := by
    ext c
    simp [and_assoc]
  rw [content_apply, hsdiff, YoungDiagram.card_filter_cells outer _ hN]
  refine sum_congr rfl fun i _ => congrArg card ?_
  ext j
  simp only [mem_filter, mem_range, mem_Ico, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  tauto

/-- **A skew tableau is determined by its row counts.** -/
theorem eq_of_rowCount_eq {T T' : SkewSemistandardYoungTableau inner outer}
    (h : ∀ i k, T.rowCount i k = T'.rowCount i k) : T = T' := by
  ext i j
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hc
    have key : ∀ x, T i j < x ↔ T' i j < x := fun x => by
      rw [T.apply_lt_iff hc.2 hc.1, T'.apply_lt_iff hc.2 hc.1, sum_congr rfl fun k _ => h i k]
    exact le_antisymm (Nat.lt_succ_iff.mp ((key _).mpr (Nat.lt_add_one _)))
      (Nat.lt_succ_iff.mp ((key _).mp (Nat.lt_add_one _)))
  · rw [T.zeros_of_notMem_sdiff hc, T'.zeros_of_notMem_sdiff hc]

/-- **Column strictness in terms of row counts**: the cells of row `i + 1` holding a letter at
most `x`, shifted by the inner diagram, end no later than the cells of row `i` holding a letter
smaller than `x`. -/
theorem rowLen_add_sum_range_rowCount_succ_le (T : SkewSemistandardYoungTableau inner outer)
    (i x : ℕ) :
    inner.rowLen (i + 1) + ∑ k ∈ range (x + 1), T.rowCount (i + 1) k ≤
      inner.rowLen i + ∑ k ∈ range x, T.rowCount i k := by
  have hpl := T.sum_range_rowCount_le (i + 1) (x + 1)
  have hanti := inner.rowLen_anti i (i + 1) (by omega)
  have hanti' := outer.rowLen_anti i (i + 1) (by omega)
  generalize hp : ∑ k ∈ range (x + 1), T.rowCount (i + 1) k = p at hpl ⊢
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · omega
  -- The last cell of row `i + 1` holding a letter at most `x`.
  obtain ⟨j, hj⟩ : ∃ j, j = inner.rowLen (i + 1) + p - 1 := ⟨_, rfl⟩
  have hTj : T (i + 1) j < x + 1 := (T.apply_lt_iff (by omega) (by omega)).mpr (by omega)
  by_cases hin : (i, j) ∈ inner
  · have := YoungDiagram.mem_iff_lt_rowLen.mp hin
    omega
  · have hlt := T.col_strict (Nat.lt_add_one i) hin
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hi : inner.rowLen i ≤ j := not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp hin)
    have := (T.apply_lt_iff (x := x) hi (by omega : j < outer.rowLen i)).mp (by omega)
    omega

/-- The row reading word of row `i` contains the letter `k` as often as the row does. -/
@[simp]
theorem count_rowReadingWord (T : SkewSemistandardYoungTableau inner outer) (i k : ℕ) :
    (T.rowReadingWord i).count k = T.rowCount i k := by
  rw [rowReadingWord_def, List.count_reverse, List.count_map_range', rowCount,
    Nat.add_sub_cancel' (YoungDiagram.rowLen_le_of_le T.le i)]

/-- Row `x` of the reading word starts with the letters of the row that are at least `m`: these
are read before the `∑_{l < m} rowCount x l` letters below `m`. -/
theorem count_take_rowReadingWord (T : SkewSemistandardYoungTableau inner outer) (x m a : ℕ) :
    ((T.rowReadingWord x).take
        (outer.rowLen x - inner.rowLen x - ∑ l ∈ range m, T.rowCount x l)).count a =
      if m ≤ a then T.rowCount x a else 0 := by
  have hr := T.sum_range_rowCount_le x m
  have hlt : ∀ {j}, inner.rowLen x ≤ j → j < outer.rowLen x →
      (T x j < m ↔ j - inner.rowLen x < ∑ l ∈ range m, T.rowCount x l) :=
    fun hi ho => T.apply_lt_iff hi ho
  generalize ∑ l ∈ range m, T.rowCount x l = r at hr hlt ⊢
  -- The letters read first are those in the columns from `inner.rowLen x + r` on.
  have hq : (T.rowReadingWord x).take (outer.rowLen x - inner.rowLen x - r) =
      ((List.range' (inner.rowLen x + r) (outer.rowLen x - inner.rowLen x - r)).map
        (T x)).reverse := by
    simp [rowReadingWord_def, List.take_reverse, ← List.map_drop, List.drop_range']
    congr 2 <;> omega
  rw [hq, List.count_reverse, List.count_map_range', rowCount_def]
  split_ifs with ha
  · congr 1
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨hj, rfl⟩
      refine ⟨⟨not_lt.mp fun hjr => ?_, by omega⟩, rfl⟩
      have := (hlt hj.1 hj.2).mpr (by omega)
      omega
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    rintro j hj rfl
    rw [mem_Ico] at hj
    have := (hlt (j := j) (by omega) (by omega)).not.mpr (by omega)
    omega

/-- The rows above row `x` of the reading word contain the letter `k` as often as the rows above
row `x` of the tableau do. -/
theorem count_flatMap_range_rowReadingWord (T : SkewSemistandardYoungTableau inner outer)
    (x k : ℕ) :
    ((List.range x).flatMap T.rowReadingWord).count k = ∑ r ∈ range x, T.rowCount r k := by
  rw [List.count_flatMap, sum_eq_multiset_sum, range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]
  simp [Function.comp_def]

/-- Reading any number `n` of rows past the last row of the outer diagram gives the reading
word. -/
theorem flatMap_range_rowReadingWord (T : SkewSemistandardYoungTableau inner outer)
    {n : ℕ} (hn : outer.colLen 0 ≤ n) :
    (List.range n).flatMap T.rowReadingWord = T.readingWord := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnil : ((List.range d).map (outer.colLen 0 + ·)).flatMap T.rowReadingWord = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun r hr => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
    simp [rowReadingWord_def, YoungDiagram.rowLen_eq_zero_iff.mpr (Nat.le_add_right _ r)]
  rw [readingWord_def, List.range_add, List.flatMap_append, hnil, List.append_nil]

/-- The rows above row `x`, followed by a prefix of row `x`, form a prefix of the reading word. -/
theorem flatMap_range_append_prefix_readingWord_of_prefix
    (T : SkewSemistandardYoungTableau inner outer) {x : ℕ} {q : List ℕ}
    (hq : q <+: T.rowReadingWord x) :
    (List.range x).flatMap T.rowReadingWord ++ q <+: T.readingWord := by
  rw [← T.flatMap_range_rowReadingWord (Nat.le_add_left _ (x + 1))]
  simpa [List.range_add, List.range_succ] using hq.trans (List.prefix_append _ _)

/-- **The reading word has the content of the tableau**: it contains each letter `k` as often as
the tableau does. -/
@[simp]
theorem count_readingWord (T : SkewSemistandardYoungTableau inner outer) (k : ℕ) :
    T.readingWord.count k = T.content k := by
  rw [readingWord_def, count_flatMap_range_rowReadingWord, sum_range_rowCount_eq_content _ _ le_rfl]

end RowCount

section OfRowCount

open Finset

/-! ### The skew tableau with prescribed row counts -/

/-- The entries of the skew tableau with prescribed row counts `m i k`, the letters lying below
`K`: the entry in column `j` of row `i` is the largest `x ≤ K` such that the letters below `x`
fill at most the first `j - inner.rowLen i` cells of the row. -/
private def fillEntry (inner outer : YoungDiagram) (K : ℕ) (m : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  if (i, j) ∈ outer ∧ (i, j) ∉ inner then
    Nat.findGreatest (fun x => ∑ l ∈ range x, m i l ≤ j - inner.rowLen i) K
  else 0

variable {K : ℕ} {m : ℕ → ℕ → ℕ}

private theorem le_fillEntry_iff
    (hsum : ∀ i, ∑ l ∈ range K, m i l = outer.rowLen i - inner.rowLen i)
    {i j x : ℕ} (hi : inner.rowLen i ≤ j) (ho : j < outer.rowLen i) :
    x ≤ fillEntry inner outer K m i j ↔ ∑ l ∈ range x, m i l ≤ j - inner.rowLen i := by
  rw [fillEntry, ite_eq_left ⟨YoungDiagram.mem_iff_lt_rowLen.mpr ho,
    fun h => (YoungDiagram.mem_iff_lt_rowLen.mp h).not_ge hi⟩]
  constructor
  · intro hx
    exact (sum_le_sum_of_subset (range_subset_range.mpr hx)).trans
      (Nat.findGreatest_spec (P := fun x => ∑ l ∈ range x, m i l ≤ j - inner.rowLen i)
        (Nat.zero_le K) (by simp))
  · intro hx
    refine Nat.le_findGreatest (not_lt.mp fun hK => ?_) hx
    have := sum_le_sum_of_subset (f := m i) (range_subset_range.mpr hK.le)
    rw [hsum] at this
    omega

/-- **The skew tableau with prescribed row counts.** Given counts `m i k` of the letters `k < K`
in the rows `i` of the skew shape `outer / inner`, filling each row with these letters in
increasing order gives a semistandard tableau when, row by row, the cells of row `i + 1` holding a
letter at most `x` end no later than the cells of row `i` holding a letter smaller than `x`. -/
def ofRowCount (hle : inner ≤ outer) (K : ℕ) (m : ℕ → ℕ → ℕ)
    (hsum : ∀ i, ∑ l ∈ range K, m i l = outer.rowLen i - inner.rowLen i)
    (hcol : ∀ i x, inner.rowLen (i + 1) + ∑ l ∈ range (x + 1), m (i + 1) l ≤
      inner.rowLen i + ∑ l ∈ range x, m i l) :
    SkewSemistandardYoungTableau inner outer where
  entry := fillEntry inner outer K m
  le := hle
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have hi : inner.rowLen i ≤ j₁ := not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp h₁)
    have ho := YoungDiagram.mem_iff_lt_rowLen.mp h₂
    refine (le_fillEntry_iff hsum (by omega) ho).mpr ?_
    exact ((le_fillEntry_iff hsum hi (by omega)).mp le_rfl).trans (by omega)
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have hi₁ : inner.rowLen i₁ ≤ j := not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp h₁)
    -- Two adjacent rows, by `hcol`.
    have step : ∀ i, inner.rowLen i ≤ j → j < outer.rowLen (i + 1) →
        fillEntry inner outer K m i j < fillEntry inner outer K m (i + 1) j := by
      intro i hi ho
      have hanti := inner.rowLen_anti i (i + 1) (by omega)
      have ho' := ho.trans_le (outer.rowLen_anti i (i + 1) (by omega))
      have h := (le_fillEntry_iff hsum hi ho').mp le_rfl
      rw [Nat.lt_iff_add_one_le]
      refine (le_fillEntry_iff hsum (by omega) ho).mpr ?_
      have := hcol i (fillEntry inner outer K m i j)
      omega
    have ho₂ := YoungDiagram.mem_iff_lt_rowLen.mp h₂
    induction i₂, hi using Nat.le_induction with
    | base => exact step i₁ hi₁ ho₂
    | succ i hi ih =>
      have hanti := inner.rowLen_anti i₁ i (by omega)
      have ho := ho₂.trans_le (outer.rowLen_anti i (i + 1) (by omega))
      exact (ih (YoungDiagram.mem_iff_lt_rowLen.mpr ho) ho).trans (step i (by omega) ho₂)
  zeros_inner' h := ite_eq_right fun h' => h'.2 h
  zeros' h := ite_eq_right fun h' => h h'.1

private theorem ofRowCount_apply (hle : inner ≤ outer) (hsum hcol) (i j : ℕ) :
    ofRowCount hle K m hsum hcol i j = fillEntry inner outer K m i j :=
  (rfl)

/-- **The entries of the skew tableau with prescribed row counts**: the entry in column `j` of
row `i` is at least `x` exactly when the letters below `x` fill at most the first
`j - inner.rowLen i` cells of the row. -/
theorem le_ofRowCount_iff (hle : inner ≤ outer) (hsum hcol) {i j x : ℕ}
    (hi : inner.rowLen i ≤ j) (ho : j < outer.rowLen i) :
    x ≤ ofRowCount hle K m hsum hcol i j ↔ ∑ l ∈ range x, m i l ≤ j - inner.rowLen i :=
  le_fillEntry_iff hsum hi ho

/-- **The filled tableau has the prescribed row counts.** -/
@[simp]
theorem rowCount_ofRowCount (hle : inner ≤ outer) (hsum hcol) (hzero : ∀ i l, K ≤ l → m i l = 0)
    (i k : ℕ) : (ofRowCount hle K m hsum hcol).rowCount i k = m i k := by
  -- The prescribed counts below `x` never exceed the row length.
  have hle' : ∀ x, ∑ l ∈ range x, m i l ≤ outer.rowLen i - inner.rowLen i := fun x => by
    rcases le_total x K with hx | hx
    · exact (hsum i).symm ▸ sum_le_sum_of_subset (range_subset_range.mpr hx)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [sum_range_add, sum_eq_zero fun l _ => hzero i _ (Nat.le_add_right _ _), add_zero,
        hsum i]
  have hS : ∀ x, ∑ l ∈ range x, (ofRowCount hle K m hsum hcol).rowCount i l =
      ∑ l ∈ range x, m i l := fun x => by
      rw [sum_range_rowCount]
      have hfilter : {j ∈ Ico (inner.rowLen i) (outer.rowLen i) |
          ofRowCount hle K m hsum hcol i j < x} =
          Ico (inner.rowLen i) (inner.rowLen i + ∑ l ∈ range x, m i l) := by
        ext j
        simp only [mem_filter, mem_Ico, ofRowCount_apply]
        constructor
        · rintro ⟨⟨hi, ho⟩, hx⟩
          have := (le_fillEntry_iff hsum hi ho).not.mp (not_le.mpr hx)
          omega
        · rintro ⟨hi, hj⟩
          have ho : j < outer.rowLen i := by have := hle' x; omega
          exact ⟨⟨hi, ho⟩, not_le.mp ((le_fillEntry_iff hsum hi ho).not.mpr (by omega))⟩
      rw [hfilter, Nat.card_Ico]
      omega
  have h₁ := hS (k + 1)
  rw [sum_range_succ, sum_range_succ, hS k] at h₁
  omega

end OfRowCount

/-! ### Straight shapes -/

/-- **The skew tableaux of straight shape `μ / ⊥` are the semistandard tableaux of shape `μ`.**
Both are fillings of the cells of `μ` stored as functions `ℕ → ℕ → ℕ`, and the equivalence keeps
the entries. -/
def botEquiv (μ : YoungDiagram) :
    SkewSemistandardYoungTableau ⊥ μ ≃ SemistandardYoungTableau μ where
  toFun T :=
    { entry := T
      row_weak' := fun hj h => T.row_weak hj h
      col_strict' := fun hi h => T.col_strict hi (YoungDiagram.notMem_bot _) h
      zeros' := fun h => T.zeros h }
  invFun T :=
    { entry := T
      le := bot_le
      row_weak' := fun hj _ h => T.row_weak hj h
      col_strict' := fun hi _ h => T.col_strict hi h
      zeros_inner' := fun h => absurd h (YoungDiagram.notMem_bot _)
      zeros' := fun h => T.zeros h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `TauCeti.SkewSemistandardYoungTableau.botEquiv` keeps the entries. -/
@[simp]
theorem botEquiv_apply {μ : YoungDiagram} (T : SkewSemistandardYoungTableau ⊥ μ) (i j : ℕ) :
    botEquiv μ T i j = T i j :=
  (rfl)

/-- The inverse of `TauCeti.SkewSemistandardYoungTableau.botEquiv` keeps the entries. -/
@[simp]
theorem botEquiv_symm_apply {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i j : ℕ) :
    (botEquiv μ).symm T i j = T i j :=
  (rfl)

/-- The identification of straight skew tableaux with semistandard tableaux preserves the
content. -/
@[simp]
theorem content_botEquiv {μ : YoungDiagram} (T : SkewSemistandardYoungTableau ⊥ μ) :
    SemistandardYoungTableau.content (botEquiv μ T) = T.content := by
  ext k
  rw [SemistandardYoungTableau.content_apply, content_apply, YoungDiagram.cells_bot,
    Finset.sdiff_empty]
  simp

end SkewSemistandardYoungTableau

end TauCeti

namespace SemistandardYoungTableau

open Finset TauCeti TauCeti.SkewSemistandardYoungTableau

variable {μ : YoungDiagram}

/-- The skew tableau of straight shape attached to a tableau `T` holds the letter `i` in its row
`r` as often as `T` does. -/
theorem rowCount_symm_botEquiv (T : SemistandardYoungTableau μ) (r i : ℕ) :
    ((botEquiv μ).symm T).rowCount r i = #{c ∈ range (μ.rowLen r) | T r c = i} := by
  rw [rowCount_def, YoungDiagram.rowLen_bot, ← range_eq_Ico]
  simp only [botEquiv_symm_apply]

/-- The letters `i` of row `r` in the columns from `j` on are among all its letters `i`. -/
theorem card_filter_le_rowCount_symm_botEquiv (T : SemistandardYoungTableau μ) (r j i : ℕ) :
    #{c ∈ range (μ.rowLen r) | j ≤ c ∧ T r c = i} ≤ ((botEquiv μ).symm T).rowCount r i := by
  rw [rowCount_symm_botEquiv]
  exact card_le_card fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.2⟩

/-- The entries of a tableau with `λ + c(T) = ν` are letters of rows of `ν`. -/
theorem apply_lt_colLen_zero_of_rowLen_add_content_eq
    {lam ν : YoungDiagram} {T : SemistandardYoungTableau μ}
    (h : ∀ i, lam.rowLen i + SemistandardYoungTableau.content T i = ν.rowLen i) {i c : ℕ}
    (hc : (i, c) ∈ μ) : T i c < ν.colLen 0 := by
  simpa using ((botEquiv μ).symm T).apply_lt_colLen_zero_of_content_le (ν := ν)
    (fun k => by
      rw [← content_botEquiv, Equiv.apply_symm_apply, ← h k]
      exact Nat.le_add_left _ _)
    (by rw [YoungDiagram.rowLen_bot]; exact Nat.zero_le c) (YoungDiagram.mem_iff_lt_rowLen.mp hc)

end SemistandardYoungTableau

namespace TauCeti

/-- Semistandard tableaux of skew shape `outer / inner` with entries in `Fin n`.
Only entries on the skew cells are bounded; entries elsewhere are zero by definition. -/
abbrev BoundedSkewSSYT (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {T : SkewSemistandardYoungTableau inner outer //
    ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T i j < n}

namespace BoundedSkewSSYT

variable {n m : ℕ} {inner outer : YoungDiagram}

/-- There are no bounded skew tableaux unless the inner diagram is contained in the outer one. -/
theorem isEmpty_of_not_le (h : ¬ inner ≤ outer) : IsEmpty (BoundedSkewSSYT n inner outer) :=
  ⟨fun T => h T.val.le⟩

/-- Every entry on a skew cell belongs to the bounded alphabet. -/
theorem entry_lt (T : BoundedSkewSSYT n inner outer) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : T.val i j < n :=
  T.property i j h

/-- Every entry on a cell of the outer diagram outside the inner one belongs to the bounded
alphabet. -/
theorem entry_lt_of_mem (T : BoundedSkewSSYT n inner outer) {i j : ℕ} (h₁ : (i, j) ∈ outer)
    (h₂ : (i, j) ∉ inner) : T.val i j < n :=
  T.entry_lt (Finset.mem_sdiff.mpr ⟨h₁, h₂⟩)

/-- A bounded skew tableau is determined by its entries on the skew cells. -/
@[ext]
theorem ext {T U : BoundedSkewSSYT n inner outer}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.val i j = U.val i j) : T = U := by
  refine Subtype.ext (SkewSemistandardYoungTableau.ext fun i j => ?_)
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h i j hc
  · rw [T.val.zeros_of_notMem_sdiff hc, U.val.zeros_of_notMem_sdiff hc]

/-- There are finitely many skew tableaux in a finite alphabet. -/
instance finite (n : ℕ) (inner outer : YoungDiagram) :
    Finite (BoundedSkewSSYT n inner outer) := by
  refine Finite.of_injective (β := ↥(outer.cells \ inner.cells) → Fin n)
    (fun T c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩) ?_
  intro T U h
  exact ext fun i j hc => congrArg Fin.val (congrFun h ⟨(i, j), hc⟩)

noncomputable instance (n : ℕ) (inner outer : YoungDiagram) :
    Fintype (BoundedSkewSSYT n inner outer) := .ofFinite _

/-- Enlarge the alphabet without changing any entry. -/
def castLE (h : n ≤ m) (T : BoundedSkewSSYT n inner outer) :
    BoundedSkewSSYT m inner outer :=
  ⟨T.val, fun _ _ hc => (T.entry_lt hc).trans_le h⟩

/-- Enlarging the alphabet leaves the underlying skew tableau unchanged. -/
@[simp]
theorem coe_castLE (h : n ≤ m) (T : BoundedSkewSSYT n inner outer) :
    (castLE h T).val = T.val :=
  (rfl)

/-- Enlargement of the alphabet is injective. -/
theorem castLE_injective (h : n ≤ m) :
    Function.Injective (castLE (inner := inner) (outer := outer) h) := by
  intro T U hTU
  exact Subtype.ext (by simpa only [coe_castLE] using congrArg Subtype.val hTU)

/-- A tableau comes from alphabet enlargement exactly when all its skew entries lie in the
smaller alphabet. -/
theorem exists_castLE_iff (h : n ≤ m) (T : BoundedSkewSSYT m inner outer) :
    (∃ U, castLE h U = T) ↔ ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.val i j < n := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.property
  · intro hT
    exact ⟨⟨T.val, hT⟩, rfl⟩

/-- A letter outside the alphabet has multiplicity zero. -/
theorem content_eq_zero (T : BoundedSkewSSYT n inner outer) {k : ℕ} (hk : n ≤ k) :
    T.val.content k = 0 := by
  rw [SkewSemistandardYoungTableau.content_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro c hc he
  have := T.entry_lt hc
  omega

/-- Straight bounded skew tableaux are precisely the native bounded semistandard tableaux. -/
def botEquiv (n : ℕ) (outer : YoungDiagram) :
    BoundedSkewSSYT n ⊥ outer ≃ BoundedSSYT n outer where
  toFun T := ⟨SkewSemistandardYoungTableau.botEquiv outer T.val,
    fun i j hc => T.entry_lt (by simpa using hc)⟩
  invFun T := ⟨(SkewSemistandardYoungTableau.botEquiv outer).symm T.val,
    fun i j hc => T.entry_lt (by simpa using hc)⟩
  left_inv T := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv T := Subtype.ext (Equiv.apply_symm_apply _ _)

/-- The straight-shape comparison preserves every entry. -/
@[simp]
theorem botEquiv_apply (T : BoundedSkewSSYT n ⊥ outer) (i j : ℕ) :
    (botEquiv n outer T).val i j = T.val i j :=
  SkewSemistandardYoungTableau.botEquiv_apply T.val i j

/-- The inverse straight-shape comparison preserves every entry. -/
@[simp]
theorem botEquiv_symm_apply (T : BoundedSSYT n outer) (i j : ℕ) :
    ((botEquiv n outer).symm T).val i j = T.val i j :=
  SkewSemistandardYoungTableau.botEquiv_symm_apply T.val i j

/-- The empty skew shape has exactly one bounded tableau, even in the empty alphabet. -/
instance (n : ℕ) (μ : YoungDiagram) : Unique (BoundedSkewSSYT n μ μ) where
  default := ⟨{
    entry := fun _ _ => 0
    le := le_rfl
    row_weak' := fun _ _ _ => le_rfl
    col_strict' := fun hi hn hm => False.elim (hn (μ.up_left_mem hi.le le_rfl hm))
    zeros_inner' := fun _ => rfl
    zeros' := fun _ => rfl }, by simp⟩
  uniq T := ext fun _ _ hc => by simp at hc

/-! ### Erasing the top letter -/

/-- **The sub-shape of small entries** of a skew tableau in the letters `{0, …, n}`: the cells of
`outer` that lie in `inner` or carry a letter smaller than the top letter `n`. It is a Young
diagram because the entries increase weakly to the right and downwards. -/
def restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) : YoungDiagram :=
  outer.strictSublevel (fun c => if c.val ∈ inner then 0 else T.val c.val.1 c.val.2 + 1)
    (fun c d hcd => by
      dsimp only
      by_cases hc : c.val ∈ inner
      · rw [ite_eq_left hc]
        exact Nat.zero_le _
      · have hd : d.val ∉ inner := fun hd => hc (inner.isLowerSet hcd hd)
        rw [ite_eq_right hc, ite_eq_right hd]
        exact Nat.succ_le_succ
          (T.val.entry_le_of_le hcd.1 hcd.2 d.property))
    (n + 1)

@[simp]
theorem mem_restrictShape {T : BoundedSkewSSYT (n + 1) inner outer} {i j : ℕ} :
    (i, j) ∈ restrictShape T ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T.val i j < n) := by
  refine (_root_.YoungDiagram.mem_strictSublevel (hf := _)).trans ?_
  dsimp only
  constructor
  · rintro ⟨hc, hlt⟩
    refine ⟨hc, ?_⟩
    by_cases hi : (i, j) ∈ inner
    · exact Or.inl hi
    · rw [ite_eq_right hi] at hlt
      exact Or.inr (by omega)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    by_cases hi : (i, j) ∈ inner
    · rw [ite_eq_left hi]
      exact Nat.succ_pos n
    · rw [ite_eq_right hi]
      have := h.resolve_left hi
      omega

/-- Reading the defining property of `TauCeti.BoundedSkewSSYT.restrictShape` off an equation
naming it. -/
theorem mem_iff_of_restrictShape_eq {T : BoundedSkewSSYT (n + 1) inner outer} {ν : YoungDiagram}
    (hν : restrictShape T = ν) {i j : ℕ} :
    (i, j) ∈ ν ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T.val i j < n) := by
  subst hν
  exact mem_restrictShape

/-- The sub-shape of small entries contains the inner diagram. -/
theorem le_restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) : inner ≤ restrictShape T := by
  rintro ⟨i, j⟩ hc
  exact mem_restrictShape.mpr ⟨T.val.le hc, Or.inl hc⟩

/-- The sub-shape of small entries is contained in the outer diagram. -/
theorem restrictShape_le (T : BoundedSkewSSYT (n + 1) inner outer) : restrictShape T ≤ outer := by
  rintro ⟨i, j⟩ hc
  exact (mem_restrictShape.mp hc).1

/-- **The sub-shape of small entries interlaces the outer diagram.** A cell of `outer` in row
`i + 1` outside `inner` carries a letter at most `n`, so by column strictness the cell above it
carries a letter smaller than `n`; this is the inequality `outerᵢ₊₁ ≤ νᵢ`. -/
theorem interlacedBy_restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) :
    YoungDiagram.InterlacedBy outer (restrictShape T) :=
  YoungDiagram.interlacedBy_iff.mpr fun i =>
    ⟨_root_.YoungDiagram.le_rowLen_iff_forall_mem.mpr fun j hj => by
      have hc : (i + 1, j) ∈ outer := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj
      have hc' : (i, j) ∈ outer := outer.up_left_mem (Nat.le_succ i) le_rfl hc
      refine mem_restrictShape.mpr ⟨hc', ?_⟩
      by_cases hi : (i, j) ∈ inner
      · exact Or.inl hi
      · have hi' : (i + 1, j) ∉ inner := fun h => hi (inner.up_left_mem (Nat.le_succ i) le_rfl h)
        have hlt : T.val i j < T.val (i + 1) j := T.val.col_strict (Nat.lt_succ_self i) hi hc
        have hbound : T.val (i + 1) j < n + 1 := T.entry_lt (by simp [hc, hi'])
        exact Or.inr (by omega),
    _root_.YoungDiagram.rowLen_le_of_le (restrictShape_le T) i⟩

/-- The sub-shape of small entries is one of the shapes interlacing the outer diagram. -/
theorem restrictShape_mem_interlacingShapes (T : BoundedSkewSSYT (n + 1) inner outer) :
    restrictShape T ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer :=
  YoungDiagram.mem_interlacingShapes.mpr ⟨interlacedBy_restrictShape T,
    _root_.YoungDiagram.colLen_le_of_le (restrictShape_le T) 0⟩

/-- **Erasing the top letter**: a skew tableau of shape `outer / inner` in the letters
`{0, …, n}` restricts to a skew tableau of shape `ν / inner` in the letters `{0, …, n - 1}`, where
`ν` is its sub-shape of small entries. The shape is passed as a parameter, together with the
equation identifying it, so that the result lives in a type that does not depend on `T`. -/
def restrict (T : BoundedSkewSSYT (n + 1) inner outer) (ν : YoungDiagram)
    (hν : restrictShape T = ν) : BoundedSkewSSYT n inner ν :=
  ⟨{ entry := fun i j => if (i, j) ∈ ν then T.val i j else 0
     le := hν ▸ le_restrictShape T
     row_weak' := fun {i j₁ j₂} hj _ hc => by
       have hc₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hc
       rw [ite_eq_left hc₁, ite_eq_left hc]
       exact T.val.row_weak hj ((mem_iff_of_restrictShape_eq hν).mp hc).1
     col_strict' := fun {i₁ i₂ j} hi hn hc => by
       have hc₁ : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl hc
       rw [ite_eq_left hc₁, ite_eq_left hc]
       exact T.val.col_strict hi hn ((mem_iff_of_restrictShape_eq hν).mp hc).1
     zeros_inner' := fun {i j} hc => by
       split_ifs
       · exact T.val.zeros_of_mem_inner hc
       · rfl
     zeros' := fun {_ _} hc => ite_eq_right hc },
    fun i j hc => by
      obtain ⟨hcν, hci⟩ := Finset.mem_sdiff.mp hc
      rw [_root_.YoungDiagram.mem_cells] at hcν hci
      change (if (i, j) ∈ ν then T.val i j else 0) < n
      rw [ite_eq_left hcν]
      exact (((mem_iff_of_restrictShape_eq hν).mp hcν).2.resolve_left hci)⟩

/-- The entries of a restricted skew tableau. -/
@[simp]
theorem restrict_apply (T : BoundedSkewSSYT (n + 1) inner outer) (ν : YoungDiagram)
    (hν : restrictShape T = ν) (i j : ℕ) :
    (restrict T ν hν).val i j = if (i, j) ∈ ν then T.val i j else 0 :=
  (rfl)

/-- **Restoring the top letter**: filling every cell of `outer / ν` with the letter `n` turns a
skew tableau of shape `ν / inner` in `n` letters into a skew tableau of shape `outer / inner` in
`n + 1` letters. Columns stay strict because `ν` interlaces `outer`, so that no column of
`outer / ν` holds two cells. -/
def extend {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) : BoundedSkewSSYT (n + 1) inner outer :=
  ⟨{ entry := fun i j => if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0
     le := T.val.le.trans h.le
     row_weak' := fun {i j₁ j₂} hj hn hc => by
       by_cases hc₂ : (i, j₂) ∈ ν
       · have hc₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hc₂
         rw [ite_eq_left hc₁, ite_eq_left hc₂]
         exact T.val.row_weak hj hc₂
       · rw [ite_eq_right hc₂, ite_eq_left hc]
         by_cases hc₁ : (i, j₁) ∈ ν
         · rw [ite_eq_left hc₁]
           exact (T.entry_lt (by simp [hc₁, hn])).le
         · rw [ite_eq_right hc₁, ite_eq_left (outer.up_left_mem le_rfl hj.le hc)]
     col_strict' := fun {i₁ i₂ j} hi hn hc => by
       have hc₁ : (i₁, j) ∈ ν := h.mem_of_lt hi hc
       rw [ite_eq_left hc₁]
       by_cases hc₂ : (i₂, j) ∈ ν
       · rw [ite_eq_left hc₂]
         exact T.val.col_strict hi hn hc₂
       · rw [ite_eq_right hc₂, ite_eq_left hc]
         exact T.entry_lt (by simp [hc₁, hn])
     zeros_inner' := fun {i j} hc => by
       rw [ite_eq_left (T.val.le hc)]
       exact T.val.zeros_of_mem_inner hc
     zeros' := fun {i j} hc => by
       rw [ite_eq_right fun hν => hc (h.le hν), ite_eq_right hc] },
    fun i j hc => by
      obtain ⟨hco, hci⟩ := Finset.mem_sdiff.mp hc
      rw [_root_.YoungDiagram.mem_cells] at hco hci
      change (if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0) < n + 1
      by_cases hcν : (i, j) ∈ ν
      · rw [ite_eq_left hcν]
        exact Nat.lt_succ_of_lt (T.entry_lt (by simp [hcν, hci]))
      · rw [ite_eq_right hcν, ite_eq_left hco]
        exact Nat.lt_succ_self n⟩

/-- The entries of an extended skew tableau. -/
@[simp]
theorem extend_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) (i j : ℕ) :
    (extend h T).val i j = if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0 :=
  (rfl)

/-- Restoring the top letter on the cells of `outer / ν` gives back `ν` as the sub-shape of small
entries. -/
@[simp]
theorem restrictShape_extend {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) : restrictShape (extend h T) = ν := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_cells, mem_restrictShape, extend_apply]
  by_cases hcν : (i, j) ∈ ν
  · rw [ite_eq_left hcν]
    refine iff_of_true ⟨h.le hcν, ?_⟩ hcν
    by_cases hci : (i, j) ∈ inner
    · exact Or.inl hci
    · exact Or.inr (T.entry_lt (by simp [hcν, hci]))
  · rw [ite_eq_right hcν]
    refine iff_of_false ?_ hcν
    rintro ⟨hco, hci | hlt⟩
    · exact hcν (T.val.le hci)
    · rw [ite_eq_left hco] at hlt
      exact lt_irrefl n hlt

/-- **The skew branching bijection, fibrewise.** The skew tableaux of shape `outer / inner` in the
letters `{0, …, n}` whose sub-shape of small entries is a given `ν` are exactly the skew tableaux
of shape `ν / inner` in the letters `{0, …, n - 1}`: erasing and restoring the top letter are
mutually inverse. -/
def fiberEquiv {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν) :
    {T : BoundedSkewSSYT (n + 1) inner outer // restrictShape T = ν} ≃
      BoundedSkewSSYT n inner ν where
  toFun T := restrict T.val ν T.property
  invFun T := ⟨extend h T, restrictShape_extend h T⟩
  left_inv := by
    rintro ⟨T, hT⟩
    refine Subtype.ext (ext fun i j hc => ?_)
    rw [extend_apply, restrict_apply]
    by_cases hν : (i, j) ∈ ν
    · rw [ite_eq_left hν, ite_eq_left hν]
    · rw [ite_eq_right hν]
      by_cases hμ : (i, j) ∈ outer
      · rw [ite_eq_left hμ]
        obtain ⟨-, hci⟩ := Finset.mem_sdiff.mp hc
        rw [_root_.YoungDiagram.mem_cells] at hci
        have hnot : ¬ T.val i j < n := fun hlt =>
          hν ((mem_iff_of_restrictShape_eq hT).mpr ⟨hμ, Or.inr hlt⟩)
        have hlt := T.entry_lt (i := i) (j := j) (by simp [hμ, hci])
        exact (show T.val i j = n by omega).symm
      · rw [ite_eq_right hμ]
        exact (T.val.zeros hμ).symm
  right_inv := by
    intro T
    refine ext fun i j hc => ?_
    rw [restrict_apply, extend_apply]
    obtain ⟨hcν, -⟩ := Finset.mem_sdiff.mp hc
    rw [_root_.YoungDiagram.mem_cells] at hcν
    rw [ite_eq_left hcν, ite_eq_left hcν]

/-- The skew branching bijection erases the top letter. -/
@[simp]
theorem fiberEquiv_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : {T : BoundedSkewSSYT (n + 1) inner outer // restrictShape T = ν}) :
    fiberEquiv h T = restrict T.val ν T.property :=
  (rfl)

/-- The inverse of the skew branching bijection restores the top letter. -/
@[simp]
theorem fiberEquiv_symm_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) :
    (fiberEquiv h).symm T = ⟨extend h T, restrictShape_extend h T⟩ :=
  (rfl)

/-- **The skew branching decomposition of a sum over tableaux**: summing over the skew tableaux of
shape `outer / inner` in the letters `{0, …, n}` is summing, over the shapes `ν` interlacing
`outer`, over the skew tableaux of shape `ν / inner` in the letters `{0, …, n - 1}`. -/
theorem sum_eq_sum_interlacingShapes {M : Type*} [AddCommMonoid M] (n : ℕ)
    (inner outer : YoungDiagram) (f : ∀ ν : YoungDiagram, BoundedSkewSSYT n inner ν → M) :
    ∑ T : BoundedSkewSSYT (n + 1) inner outer, f (restrictShape T) (restrict T _ rfl) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer,
        ∑ T : BoundedSkewSSYT n inner ν, f ν T := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun T _ => restrictShape_mem_interlacingShapes T)
    (fun T => f (restrictShape T) (restrict T (restrictShape T) rfl))]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.sum_subtype (p := fun T : BoundedSkewSSYT (n + 1) inner outer => restrictShape T = ν)
    _ (fun T => by simp)]
  refine Fintype.sum_equiv (fiberEquiv (YoungDiagram.mem_interlacingShapes.mp hν).1) _ _
    fun T => ?_
  obtain ⟨T, hT⟩ := T
  subst hT
  rfl

end BoundedSkewSSYT

/-! ### Bounded skew tableaux as fillings of the skew cells -/

section Filling

variable {n : ℕ} {ι κ ι' κ' : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder ι']
  [LinearOrder κ']

/-- A filling of a finite set of cells by letters is semistandard when it weakly increases along
each row and strictly increases down each column. The first coordinate of a cell is its row. -/
def IsSemistandardFilling (C : Finset (ι × κ)) (f : C → Fin n) : Prop :=
  ∀ c d : C, (c.val.1 = d.val.1 → c.val.2 < d.val.2 → f c ≤ f d) ∧
    (c.val.2 = d.val.2 → c.val.1 < d.val.1 → f c < f d)

/-- Unfold the definition of a semistandard filling. -/
theorem isSemistandardFilling_iff {C : Finset (ι × κ)} {f : C → Fin n} :
    IsSemistandardFilling C f ↔ ∀ c d : C,
      (c.val.1 = d.val.1 → c.val.2 < d.val.2 → f c ≤ f d) ∧
        (c.val.2 = d.val.2 → c.val.1 < d.val.1 → f c < f d) :=
  Iff.rfl

instance (C : Finset (ι × κ)) : DecidablePred (IsSemistandardFilling (n := n) C) := fun _ =>
  decidable_of_iff' _ isSemistandardFilling_iff

omit [LinearOrder ι] [LinearOrder κ] in
/-- Semistandardness of a filling of cells moved by `(i, j) ↦ (φ i, ψ j)`, with `φ` and `ψ`
injective, read on the original cells. Here `e` matches each cell with its image, and the letters
are transformed by `g`. -/
theorem isSemistandardFilling_comp_symm_iff {C : Finset (ι × κ)} {C' : Finset (ι' × κ')}
    {φ : ι → ι'} {ψ : κ → κ'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (e : C ≃ C') (he : ∀ c, (e c : ι' × κ') = (φ c.val.1, ψ c.val.2)) (g : Fin n → Fin n)
    (f : C → Fin n) :
    IsSemistandardFilling C' (g ∘ f ∘ e.symm) ↔
      ∀ c d : C, (c.val.1 = d.val.1 → ψ c.val.2 < ψ d.val.2 → g (f c) ≤ g (f d)) ∧
        (c.val.2 = d.val.2 → φ c.val.1 < φ d.val.1 → g (f c) < g (f d)) := by
  simp only [IsSemistandardFilling, ← e.forall_congr_right, he, Function.comp_apply,
    Equiv.symm_apply_apply, hφ.eq_iff, hψ.eq_iff]

namespace BoundedSkewSSYT

variable {inner outer : YoungDiagram}

/-- A bounded skew tableau, read as a filling of its skew cells. -/
def toFilling (T : BoundedSkewSSYT n inner outer) :
    (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n :=
  fun c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩

/-- The filling of a bounded skew tableau has the entries of the tableau. -/
@[simp]
theorem coe_toFilling (T : BoundedSkewSSYT n inner outer)
    (c : (outer.cells \ inner.cells : Finset (ℕ × ℕ))) :
    (toFilling T c : ℕ) = T.val c.val.1 c.val.2 :=
  (rfl)

/-- The filling of the skew cells by a bounded skew tableau is semistandard. -/
theorem isSemistandardFilling_toFilling (T : BoundedSkewSSYT n inner outer) :
    IsSemistandardFilling _ (toFilling T) := by
  rintro ⟨⟨i, j⟩, hc⟩ ⟨⟨i', j'⟩, hd⟩
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc hd
  simp only [Fin.le_def, Fin.lt_def, coe_toFilling]
  refine ⟨fun hr hj => ?_, fun hj hr => ?_⟩
  · subst hr
    exact T.val.row_weak hj hd.1
  · subst hj
    exact T.val.col_strict hr hc.2 hd.1

/-- The filling of the skew cells by a function on them, extended by zero. -/
private def fillingEntry (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n)
    (i j : ℕ) : ℕ :=
  if h : (i, j) ∈ outer.cells \ inner.cells then f ⟨(i, j), h⟩ else 0

private theorem fillingEntry_of_mem (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n)
    {i j : ℕ} (h : (i, j) ∈ outer.cells \ inner.cells) : fillingEntry f i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h

private theorem fillingEntry_of_notMem
    (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : fillingEntry f i j = 0 :=
  dite_eq_right h

/-- A semistandard filling of the skew cells, as a skew tableau. -/
private def ofFillingTableau (hle : inner ≤ outer)
    (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n)
    (hf : IsSemistandardFilling _ f) : SkewSemistandardYoungTableau inner outer where
  entry := fillingEntry f
  le := hle
  row_weak' {i _ _} hj h₁ h₂ := by
    obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩) h₁ h₂
    rw [fillingEntry_of_mem f m₁, fillingEntry_of_mem f m₂]
    exact Fin.le_def.1 ((hf ⟨_, m₁⟩ ⟨_, m₂⟩).1 rfl hj)
  col_strict' {_ _ j} hi h₁ h₂ := by
    obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
    rw [fillingEntry_of_mem f m₁, fillingEntry_of_mem f m₂]
    exact Fin.lt_def.1 ((hf ⟨_, m₁⟩ ⟨_, m₂⟩).2 rfl hi)
  zeros_inner' h := fillingEntry_of_notMem f fun hm => (Finset.mem_sdiff.1 hm).2 h
  zeros' h := fillingEntry_of_notMem f fun hm => h (Finset.mem_sdiff.1 hm).1

private theorem ofFillingTableau_apply (hle : inner ≤ outer)
    (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n) (hf : IsSemistandardFilling _ f)
    (i j : ℕ) : ofFillingTableau hle f hf i j = fillingEntry f i j :=
  (rfl)

/-- A semistandard filling of the skew cells, as a bounded skew tableau. -/
private def ofFilling (hle : inner ≤ outer)
    (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n) (hf : IsSemistandardFilling _ f) :
    BoundedSkewSSYT n inner outer :=
  ⟨ofFillingTableau hle f hf, fun i j h => by
    rw [ofFillingTableau_apply, fillingEntry_of_mem f h]
    exact (f _).is_lt⟩

private theorem coe_ofFilling (hle : inner ≤ outer)
    (f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n) (hf : IsSemistandardFilling _ f) :
    (ofFilling hle f hf).val = ofFillingTableau hle f hf :=
  (rfl)

/-- Bounded skew tableaux of shape `outer / inner` are the semistandard fillings of the skew
cells. -/
def equivFilling (hle : inner ≤ outer) :
    BoundedSkewSSYT n inner outer ≃
      {f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n // IsSemistandardFilling _ f} where
  toFun T := ⟨toFilling T, isSemistandardFilling_toFilling T⟩
  invFun f := ofFilling hle f.val f.property
  left_inv T := ext fun i j h => by
    rw [coe_ofFilling, ofFillingTableau_apply, fillingEntry_of_mem _ h, coe_toFilling]
  right_inv f := Subtype.ext <| funext fun c => Fin.ext <| by
    rw [coe_toFilling, coe_ofFilling, ofFillingTableau_apply, fillingEntry_of_mem _ c.property]

/-- The filling attached to a bounded skew tableau by `equivFilling` is `toFilling`. -/
@[simp]
theorem coe_equivFilling_apply (hle : inner ≤ outer) (T : BoundedSkewSSYT n inner outer) :
    (equivFilling hle T : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n) = toFilling T :=
  (rfl)

/-- On a skew cell, the bounded skew tableau attached to a semistandard filling by
`(equivFilling hle).symm` has the letter of the filling as its entry. -/
@[simp]
theorem equivFilling_symm_apply_val (hle : inner ≤ outer)
    (f : {f : (outer.cells \ inner.cells : Finset (ℕ × ℕ)) → Fin n // IsSemistandardFilling _ f})
    {i j : ℕ} (h : (i, j) ∈ outer.cells \ inner.cells) :
    ((equivFilling hle).symm f).val i j = f.val ⟨(i, j), h⟩ :=
  fillingEntry_of_mem f.val h

end BoundedSkewSSYT

end Filling

/-! ### Splitting the alphabet

A skew tableau of shape `outer / inner` in the letters `{0, …, d + e - 1}` splits at the letter
`d`. The cells of `inner` together with the skew cells carrying a letter below `d` form a diagram
`ν` between `inner` and `outer`; the entries below `d` form a tableau of shape `ν / inner` in the
first `d` letters, and the remaining entries, lowered by `d`, form a tableau of shape `outer / ν`
in `e` letters. Conversely two such tableaux glue to a tableau of shape `outer / inner`, and the
two constructions are inverse to each other.

The construction follows the branching bijection of
`TauCeti/Combinatorics/Young/Interlacing.lean`, which removes the largest letter of a tableau:
`TauCeti.BoundedSSYT.restrictShape`, `TauCeti.BoundedSSYT.restrict`,
`TauCeti.BoundedSSYT.fiberEquiv` and `TauCeti.BoundedSSYT.sum_eq_sum_interlacingShapes`. -/

namespace SkewSemistandardYoungTableau

variable {inner outer : YoungDiagram}

/-- **The split shape at the letter `d`**: the cells of `outer` lying in `inner` or carrying an
entry smaller than `d`, that is `inner` joined with the strict sublevel diagram of the entries at
`d`. The entries increase weakly to the right and downwards
(`TauCeti.SkewSemistandardYoungTableau.entry_le_of_le`), so the sublevel diagram is defined. -/
def splitShape (T : SkewSemistandardYoungTableau inner outer) (d : ℕ) : YoungDiagram :=
  inner ⊔ outer.strictSublevel (fun c => T c.val.1 c.val.2)
    (fun _ c h => T.entry_le_of_le h.1 h.2 c.property) d

/-- A cell lies in the split shape at `d` exactly when it is a cell of `outer` lying in `inner` or
carrying an entry smaller than `d`. -/
@[simp]
theorem mem_splitShape {T : SkewSemistandardYoungTableau inner outer} {d i j : ℕ} :
    (i, j) ∈ T.splitShape d ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T i j < d) := by
  refine YoungDiagram.mem_sup.trans ((or_congr_right (YoungDiagram.mem_strictSublevel
    (hf := _))).trans ?_)
  exact ⟨fun h => h.elim (fun hin => ⟨T.le hin, Or.inl hin⟩) fun ⟨hc, hlt⟩ => ⟨hc, Or.inr hlt⟩,
    fun ⟨hc, h⟩ => h.imp_right fun hlt => ⟨hc, hlt⟩⟩

/-- The split shape contains the inner diagram. -/
theorem le_splitShape (T : SkewSemistandardYoungTableau inner outer) (d : ℕ) :
    inner ≤ T.splitShape d := by
  rintro ⟨i, j⟩ hc
  exact mem_splitShape.mpr ⟨T.le hc, Or.inl hc⟩

/-- The split shape is contained in the outer diagram. -/
theorem splitShape_le (T : SkewSemistandardYoungTableau inner outer) (d : ℕ) :
    T.splitShape d ≤ outer := by
  rintro ⟨i, j⟩ hc
  exact (mem_splitShape.mp hc).1

end SkewSemistandardYoungTableau

namespace BoundedSkewSSYT

variable {d e : ℕ} {inner ν outer : YoungDiagram}

/-- Reading the defining property of `TauCeti.SkewSemistandardYoungTableau.splitShape` off an
equation naming it. -/
private theorem mem_iff_of_splitShape_eq {T : BoundedSkewSSYT (d + e) inner outer}
    (hν : T.val.splitShape d = ν) {i j : ℕ} :
    (i, j) ∈ ν ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T.val i j < d) := by
  subst hν
  exact SkewSemistandardYoungTableau.mem_splitShape

/-- A cell outside the split shape lies outside the inner diagram. -/
private theorem notMem_inner_of_notMem {T : BoundedSkewSSYT (d + e) inner outer}
    (hν : T.val.splitShape d = ν) {i j : ℕ} (h : (i, j) ∉ ν) : (i, j) ∉ inner :=
  fun h' => h ((mem_iff_of_splitShape_eq hν).mpr ⟨T.val.le h', Or.inl h'⟩)

/-- A cell of the outer diagram outside the split shape at `d` carries an entry at least `d`. -/
private theorem le_of_notMem_of_mem_outer {T : BoundedSkewSSYT (d + e) inner outer}
    (hν : T.val.splitShape d = ν) {i j : ℕ} (hout : (i, j) ∈ outer) (h : (i, j) ∉ ν) :
    d ≤ T.val i j :=
  Nat.le_of_not_lt fun hlt => h ((mem_iff_of_splitShape_eq hν).mpr ⟨hout, Or.inr hlt⟩)

/-- The filling underlying `TauCeti.BoundedSkewSSYT.lowerPart`. -/
private def lowerTableau (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) : SkewSemistandardYoungTableau inner ν where
  entry i j := if (i, j) ∈ ν then T.val i j else 0
  le := hν ▸ T.val.le_splitShape d
  row_weak' {i j₁ j₂} hj _ h₂ := by
    rw [ite_eq_left (ν.up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]
    exact T.val.row_weak hj ((mem_iff_of_splitShape_eq hν).mp h₂).1
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    rw [ite_eq_left (ν.up_left_mem hi.le le_rfl h₂), ite_eq_left h₂]
    exact T.val.col_strict hi h₁ ((mem_iff_of_splitShape_eq hν).mp h₂).1
  zeros_inner' {i j} h := by
    split_ifs
    · exact T.val.zeros_of_mem_inner h
    · rfl
  zeros' h := ite_eq_right h

private theorem lowerTableau_apply (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) (i j : ℕ) :
    lowerTableau T ν hν i j = if (i, j) ∈ ν then T.val i j else 0 :=
  (rfl)

/-- **The lower part of a tableau split at `d`**: the entries smaller than `d`, as a tableau of
shape `ν / inner` in `d` letters, where `ν` is the split shape. The shape is passed as a parameter,
together with the equation identifying it, so that the result lives in a type that does not depend
on `T`. -/
def lowerPart (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) : BoundedSkewSSYT d inner ν :=
  ⟨lowerTableau T ν hν, fun i j hc => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
    rw [lowerTableau_apply, ite_eq_left hc.1]
    exact ((mem_iff_of_splitShape_eq hν).mp hc.1).2.resolve_left hc.2⟩

/-- The entries of the lower part of a split tableau. -/
@[simp]
theorem lowerPart_apply (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) (i j : ℕ) :
    (lowerPart T ν hν).val i j = if (i, j) ∈ ν then T.val i j else 0 :=
  lowerTableau_apply T ν hν i j

/-- The filling underlying `TauCeti.BoundedSkewSSYT.upperPart`. -/
private def upperTableau (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) : SkewSemistandardYoungTableau ν outer where
  entry i j := if (i, j) ∈ ν then 0 else T.val i j - d
  le := hν ▸ T.val.splitShape_le d
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    rw [ite_eq_right h₁, ite_eq_right fun h => h₁ (ν.up_left_mem le_rfl hj.le h)]
    exact Nat.sub_le_sub_right (T.val.row_weak hj h₂) d
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    rw [ite_eq_right h₁, ite_eq_right fun h => h₁ (ν.up_left_mem hi.le le_rfl h)]
    have hd := le_of_notMem_of_mem_outer hν (outer.up_left_mem hi.le le_rfl h₂) h₁
    have := T.val.col_strict hi (notMem_inner_of_notMem hν h₁) h₂
    omega
  zeros_inner' h := ite_eq_left h
  zeros' {i j} h := by
    rw [ite_eq_right fun hν' => h ((hν ▸ T.val.splitShape_le d) hν'), T.val.zeros h, Nat.zero_sub]

private theorem upperTableau_apply (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) (i j : ℕ) :
    upperTableau T ν hν i j = if (i, j) ∈ ν then 0 else T.val i j - d :=
  (rfl)

/-- **The upper part of a tableau split at `d`**: the entries at least `d`, lowered by `d`, as a
tableau of shape `outer / ν` in `e` letters, where `ν` is the split shape. The shape is passed as a
parameter, together with the equation identifying it, so that the result lives in a type that does
not depend on `T`. -/
def upperPart (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) : BoundedSkewSSYT e ν outer :=
  ⟨upperTableau T ν hν, fun i j hc => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
    rw [upperTableau_apply, ite_eq_right hc.2]
    have hd := le_of_notMem_of_mem_outer hν hc.1 hc.2
    have := T.entry_lt_of_mem hc.1 (notMem_inner_of_notMem hν hc.2)
    omega⟩

/-- The entries of the upper part of a split tableau. -/
@[simp]
theorem upperPart_apply (T : BoundedSkewSSYT (d + e) inner outer) (ν : YoungDiagram)
    (hν : T.val.splitShape d = ν) (i j : ℕ) :
    (upperPart T ν hν).val i j = if (i, j) ∈ ν then 0 else T.val i j - d :=
  upperTableau_apply T ν hν i j

/-- The filling underlying `TauCeti.BoundedSkewSSYT.glue`. -/
private def glueTableau (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) :
    SkewSemistandardYoungTableau inner outer where
  entry i j := if (i, j) ∈ ν then U.val i j else if (i, j) ∈ outer then V.val i j + d else 0
  le := U.val.le.trans V.val.le
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    by_cases hν₂ : (i, j₂) ∈ ν
    · rw [ite_eq_left (ν.up_left_mem le_rfl hj.le hν₂), ite_eq_left hν₂]
      exact U.val.row_weak hj hν₂
    rw [ite_eq_right hν₂, ite_eq_left h₂]
    by_cases hν₁ : (i, j₁) ∈ ν
    · rw [ite_eq_left hν₁]
      have := U.entry_lt_of_mem hν₁ h₁
      omega
    · rw [ite_eq_right hν₁, ite_eq_left (outer.up_left_mem le_rfl hj.le h₂)]
      have := V.val.row_weak hj h₂
      omega
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    by_cases hν₂ : (i₂, j) ∈ ν
    · rw [ite_eq_left (ν.up_left_mem hi.le le_rfl hν₂), ite_eq_left hν₂]
      exact U.val.col_strict hi h₁ hν₂
    rw [ite_eq_right hν₂, ite_eq_left h₂]
    by_cases hν₁ : (i₁, j) ∈ ν
    · rw [ite_eq_left hν₁]
      have := U.entry_lt_of_mem hν₁ h₁
      omega
    · rw [ite_eq_right hν₁, ite_eq_left (outer.up_left_mem hi.le le_rfl h₂)]
      have := V.val.col_strict hi hν₁ h₂
      omega
  zeros_inner' h := by
    rw [ite_eq_left (U.val.le h)]
    exact U.val.zeros_of_mem_inner h
  zeros' h := by
    rw [ite_eq_right fun hν => h (V.val.le hν), ite_eq_right h]

private theorem glueTableau_apply (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer)
    (i j : ℕ) :
    glueTableau U V i j =
      if (i, j) ∈ ν then U.val i j else if (i, j) ∈ outer then V.val i j + d else 0 :=
  (rfl)

/-- **Gluing along the letter `d`**: a tableau of shape `ν / inner` in `d` letters and a tableau of
shape `outer / ν` in `e` letters, the latter raised by `d`, form a tableau of shape
`outer / inner` in `d + e` letters. -/
def glue (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) :
    BoundedSkewSSYT (d + e) inner outer :=
  ⟨glueTableau U V, fun i j hc => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
    rw [glueTableau_apply]
    by_cases hν : (i, j) ∈ ν
    · rw [ite_eq_left hν]
      have := U.entry_lt_of_mem hν hc.2
      omega
    · rw [ite_eq_right hν, ite_eq_left hc.1]
      have := V.entry_lt_of_mem hc.1 hν
      omega⟩

/-- The entries of a glued tableau. -/
@[simp]
theorem glue_apply (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) (i j : ℕ) :
    (glue U V).val i j =
      if (i, j) ∈ ν then U.val i j else if (i, j) ∈ outer then V.val i j + d else 0 :=
  glueTableau_apply U V i j

/-- Gluing along the letter `d` recovers `ν` as the split shape at `d`. -/
@[simp]
theorem splitShape_glue (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) :
    (glue U V).val.splitShape d = ν := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, SkewSemistandardYoungTableau.mem_splitShape, glue_apply]
  constructor
  · rintro ⟨hout, hin | hlt⟩
    · exact U.val.le hin
    · by_contra hν
      rw [ite_eq_right hν, ite_eq_left hout] at hlt
      omega
  · intro hν
    refine ⟨V.val.le hν, ?_⟩
    by_cases hin : (i, j) ∈ inner
    · exact Or.inl hin
    · rw [ite_eq_left hν]
      exact Or.inr (U.entry_lt_of_mem hν hin)

/-- The lower part of a glued tableau is the first tableau glued. -/
@[simp]
theorem lowerPart_glue (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) :
    lowerPart (glue U V) ν (splitShape_glue U V) = U := by
  refine ext fun i j hc => ?_
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
  simp only [lowerPart_apply, glue_apply, ite_eq_left hc.1]

/-- The upper part of a glued tableau is the second tableau glued. -/
@[simp]
theorem upperPart_glue (U : BoundedSkewSSYT d inner ν) (V : BoundedSkewSSYT e ν outer) :
    upperPart (glue U V) ν (splitShape_glue U V) = V := by
  refine ext fun i j hc => ?_
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
  simp only [upperPart_apply, glue_apply, ite_eq_right hc.2, ite_eq_left hc.1,
    Nat.add_sub_cancel]

/-- Gluing the two parts of a tableau split at `d` gives back the tableau. -/
@[simp]
theorem glue_lowerPart_upperPart (T : BoundedSkewSSYT (d + e) inner outer)
    (hν : T.val.splitShape d = ν) : glue (lowerPart T ν hν) (upperPart T ν hν) = T := by
  refine ext fun i j hc => ?_
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
  simp only [glue_apply, lowerPart_apply, upperPart_apply]
  by_cases hν' : (i, j) ∈ ν
  · rw [ite_eq_left hν', ite_eq_left hν']
  · rw [ite_eq_right hν', ite_eq_left hc.1, ite_eq_right hν']
    have hd := le_of_notMem_of_mem_outer hν hc.1 hν'
    omega

/-- **Splitting the alphabet, fibrewise.** The tableaux of shape `outer / inner` in `d + e`
letters with split shape `ν` at `d` correspond to pairs of a tableau of shape `ν / inner` in `d`
letters and a tableau of shape `outer / ν` in `e` letters. -/
def splitEquiv (ν : YoungDiagram) :
    {T : BoundedSkewSSYT (d + e) inner outer // T.val.splitShape d = ν} ≃
      BoundedSkewSSYT d inner ν × BoundedSkewSSYT e ν outer where
  toFun T := (lowerPart T.val ν T.property, upperPart T.val ν T.property)
  invFun p := ⟨glue p.1 p.2, splitShape_glue p.1 p.2⟩
  left_inv T := Subtype.ext (glue_lowerPart_upperPart T.val T.property)
  right_inv p := Prod.ext (lowerPart_glue p.1 p.2) (upperPart_glue p.1 p.2)

/-- The splitting bijection takes the lower and the upper part. -/
@[simp]
theorem splitEquiv_apply (ν : YoungDiagram)
    (T : {T : BoundedSkewSSYT (d + e) inner outer // T.val.splitShape d = ν}) :
    splitEquiv ν T = (lowerPart T.val ν T.property, upperPart T.val ν T.property) :=
  (rfl)

/-- The inverse of the splitting bijection glues the two parts. -/
@[simp]
theorem splitEquiv_symm_apply (ν : YoungDiagram)
    (p : BoundedSkewSSYT d inner ν × BoundedSkewSSYT e ν outer) :
    (splitEquiv ν).symm p = ⟨glue p.1 p.2, splitShape_glue p.1 p.2⟩ :=
  (rfl)

/-- **Splitting the alphabet in a sum over tableaux**: summing over the tableaux of shape
`outer / inner` in `d + e` letters is summing, over the diagrams `ν` between `inner` and `outer`,
over the pairs of a tableau of shape `ν / inner` in `d` letters and a tableau of shape `outer / ν`
in `e` letters. -/
theorem sum_eq_sum_Icc {M : Type*} [AddCommMonoid M] (d e : ℕ) (inner outer : YoungDiagram)
    (f : ∀ ν : YoungDiagram, BoundedSkewSSYT d inner ν → BoundedSkewSSYT e ν outer → M) :
    ∑ T : BoundedSkewSSYT (d + e) inner outer,
        f (T.val.splitShape d) (lowerPart T _ rfl) (upperPart T _ rfl) =
      ∑ ν ∈ Finset.Icc inner outer, ∑ U : BoundedSkewSSYT d inner ν,
        ∑ V : BoundedSkewSSYT e ν outer, f ν U V := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => T.val.splitShape d)
    (t := Finset.Icc inner outer)
    (fun T _ => Finset.mem_Icc.mpr ⟨T.val.le_splitShape d, T.val.splitShape_le d⟩)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_subtype (p := fun T : BoundedSkewSSYT (d + e) inner outer =>
    T.val.splitShape d = ν) _ (fun T => by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitEquiv ν) _ _ fun T => ?_
  obtain ⟨T, rfl⟩ := T
  rw [splitEquiv_apply]

/-- Splitting at `d` keeps the multiplicity of every letter below `d`. -/
@[simp]
theorem content_lowerPart (T : BoundedSkewSSYT (d + e) inner outer)
    (hν : T.val.splitShape d = ν) {k : ℕ} (hk : k < d) :
    (lowerPart T ν hν).val.content k = T.val.content k := by
  rw [SkewSemistandardYoungTableau.content_apply, SkewSemistandardYoungTableau.content_apply]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, lowerPart_apply]
  have h := mem_iff_of_splitShape_eq hν (i := i) (j := j)
  have hle : ν ≤ outer := hν ▸ T.val.splitShape_le d
  constructor
  · rintro ⟨⟨hν', hin⟩, hk'⟩
    rw [ite_eq_left hν'] at hk'
    exact ⟨⟨hle hν', hin⟩, hk'⟩
  · rintro ⟨⟨hout, hin⟩, rfl⟩
    have hν' : (i, j) ∈ ν := h.mpr ⟨hout, Or.inr hk⟩
    exact ⟨⟨hν', hin⟩, by rw [ite_eq_left hν']⟩

/-- Splitting at `d` lowers every letter of the upper part by `d`, keeping its multiplicity. -/
@[simp]
theorem content_upperPart (T : BoundedSkewSSYT (d + e) inner outer)
    (hν : T.val.splitShape d = ν) (k : ℕ) :
    (upperPart T ν hν).val.content k = T.val.content (d + k) := by
  rw [SkewSemistandardYoungTableau.content_apply, SkewSemistandardYoungTableau.content_apply]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, upperPart_apply]
  have h := mem_iff_of_splitShape_eq hν (i := i) (j := j)
  constructor
  · rintro ⟨⟨hout, hν'⟩, hk'⟩
    rw [ite_eq_right hν'] at hk'
    have hd := le_of_notMem_of_mem_outer hν hout hν'
    exact ⟨⟨hout, notMem_inner_of_notMem hν hν'⟩, by omega⟩
  · rintro ⟨⟨hout, hin'⟩, hk'⟩
    have hν' : (i, j) ∉ ν := fun h' => by
      rcases (h.mp h').2 with h'' | h''
      · exact hin' h''
      · omega
    exact ⟨⟨hout, hν'⟩, by rw [ite_eq_right hν']; omega⟩

end BoundedSkewSSYT

end TauCeti
