/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.KnuthEquiv
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# The Knuth reading word of a skew tableau

The **Knuth reading word** of a semistandard tableau of skew shape `outer / inner` reads its rows
from the bottom row up, each from left to right. It is the word meant when a skew tableau is said to
be Knuth equivalent to a word or to another tableau. The word
`TauCeti.SkewSemistandardYoungTableau.readingWord`, on which the ballot condition of the
Littlewood--Richardson rule is imposed, reads the rows from the top row down, each from right to
left. Each of the two words is the reverse of the other
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_reverse_readingWord`).

For example, the tableau of shape `(4, 4, 3) / (2)` with rows `1 2`, `3 5 6 8` and `4 7 9` has the
Knuth reading word `4 7 9 3 5 6 8 1 2`.

The letters of the word are the entries of the tableau, with multiplicity
(`TauCeti.SkewSemistandardYoungTableau.coe_knuthReadingWord`), and a tableau of a given skew shape
is determined by its word (`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_injective`). The
word is that of the list of rows of the tableau, in the sense of `List.rowsKnuthReadingWord`
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_rowsKnuthReadingWord`).

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord`: the Knuth reading word of a skew
  semistandard tableau.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Definition A1.1.5.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The word is
  `EnumerativeCombinatorics.SkewFilling.readingWord` in `EnumerativeCombinatorics/Definitions.lean`,
  there for a filling of any finite set of cells, and
  `SemistandardYoungTableau.knuthReadingWord_symm_botEquiv` is
  `EnumerativeCombinatorics.SkewFilling.readingWord_ofSSYT` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- The **Knuth reading word** of a skew semistandard tableau: its rows from the bottom row up, each
from left to right. -/
def knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) : List ℕ :=
  (range (outer.colLen 0)).reverse.flatMap fun i =>
    (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i)

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord`. -/
theorem knuthReadingWord_def (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = (range (outer.colLen 0)).reverse.flatMap fun i =>
      (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i) := (rfl)

/-- **The two reading words of a skew tableau are the reverses of each other**: the Knuth reading
word is the Littlewood--Richardson reading word read backwards. -/
theorem knuthReadingWord_eq_reverse_readingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = T.readingWord.reverse := by
  simp [knuthReadingWord_def, readingWord_def, rowReadingWord_def, reverse_flatMap,
    Function.comp_def]

/-- The Knuth reading word read backwards is the Littlewood--Richardson reading word. -/
@[simp]
theorem reverse_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord.reverse = T.readingWord := by
  rw [knuthReadingWord_eq_reverse_readingWord, reverse_reverse]

/-- The Knuth reading word may be read starting from any row weakly below the last row of the outer
diagram, since the rows in between are empty. -/
theorem flatMap_reverse_range_eq_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer)
    {n : ℕ} (hn : outer.colLen 0 ≤ n) :
    ((range n).reverse.flatMap fun i =>
      (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i)) =
        T.knuthReadingWord := by
  rw [knuthReadingWord_eq_reverse_readingWord, ← T.flatMap_range_rowReadingWord hn]
  simp [rowReadingWord_def, reverse_flatMap, Function.comp_def]

/-- The Knuth reading word of a skew tableau is that of its list of rows, listed from top to
bottom. -/
theorem knuthReadingWord_eq_rowsKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = rowsKnuthReadingWord ((range (outer.colLen 0)).map fun i =>
      (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i)) := by
  rw [knuthReadingWord_def, rowsKnuthReadingWord_def, ← map_reverse, flatMap_def]

/-- The Knuth reading word contains each letter as often as the tableau does. -/
@[simp]
theorem count_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (k : ℕ) :
    T.knuthReadingWord.count k = T.content k := by
  rw [knuthReadingWord_eq_reverse_readingWord, count_reverse, count_readingWord]

/-- **The letters of the Knuth reading word are the entries of the tableau**, with multiplicity. -/
@[simp]
theorem coe_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    (T.knuthReadingWord : Multiset ℕ) = Finsupp.toMultiset T.content := by
  ext k
  rw [Multiset.coe_count, count_knuthReadingWord, Finsupp.count_toMultiset]

/-- The Knuth reading word has as many letters as the skew shape has cells. -/
@[simp]
theorem length_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord.length = outer.card - inner.card := by
  rw [← Multiset.coe_card, coe_knuthReadingWord, Finsupp.card_toMultiset, Function.id_def,
    sum_content]

/-- The letters of the Knuth reading word are the entries of the cells of the skew shape. -/
@[simp]
theorem mem_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) {k : ℕ} :
    k ∈ T.knuthReadingWord ↔ ∃ i j, (i, j) ∉ inner ∧ (i, j) ∈ outer ∧ T i j = k := by
  rw [← count_pos_iff, count_knuthReadingWord, content_apply, Finset.card_pos]
  simp [Finset.Nonempty, and_assoc, and_left_comm]

/-- **A tableau of a given skew shape is determined by its Knuth reading word.** -/
theorem knuthReadingWord_injective :
    Function.Injective (knuthReadingWord (inner := inner) (outer := outer)) := by
  intro T U h
  -- The rows of the two tableaux have the same lengths, so equal words have equal rows.
  rw [knuthReadingWord_def, knuthReadingWord_def, flatMap_def, flatMap_def] at h
  have hrows := map_inj_left.mp (eq_iff_flatten_eq.mpr ⟨h, by simp [Function.comp_def]⟩)
  refine eq_of_rowCount_eq fun i k => ?_
  obtain hi | hi := lt_or_ge i (outer.colLen 0)
  · rw [← count_rowReadingWord, ← count_rowReadingWord, rowReadingWord_def, rowReadingWord_def,
      hrows i (by simpa using hi)]
  · rw [rowCount_eq_zero_of_colLen_le _ hi, rowCount_eq_zero_of_colLen_le _ hi]

/-- Two tableaux of the same skew shape have the same Knuth reading word exactly when they are
equal. -/
@[simp]
theorem knuthReadingWord_inj {T U : SkewSemistandardYoungTableau inner outer} :
    T.knuthReadingWord = U.knuthReadingWord ↔ T = U :=
  knuthReadingWord_injective.eq_iff

end TauCeti.SkewSemistandardYoungTableau

namespace SemistandardYoungTableau

open List TauCeti.SkewSemistandardYoungTableau

/-- The Knuth reading word of a semistandard tableau of straight shape `μ`, as a skew tableau of
shape `μ / ⊥`, is that of its list of rows. -/
theorem knuthReadingWord_symm_botEquiv {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ((botEquiv μ).symm T).knuthReadingWord =
      rowsKnuthReadingWord ((range (μ.colLen 0)).map fun i => (range (μ.rowLen i)).map (T i)) := by
  simp [knuthReadingWord_eq_rowsKnuthReadingWord, range_eq_range', funext (botEquiv_symm_apply T _)]

end SemistandardYoungTableau
