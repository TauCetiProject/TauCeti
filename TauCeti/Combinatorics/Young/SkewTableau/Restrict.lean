/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.KnuthReadingWord

/-!
# Reading words of restricted skew tableaux

The restriction `TauCeti.SkewSemistandardYoungTableau.restrict` of a semistandard skew tableau to
the letters in an interval `[k, l)` keeps the entries `x` with `k ≤ x < l` in their cells. This file
shows that its reading words are those of the tableau with the letters outside `[k, l)` deleted. So
statements about the entries of a tableau in an interval become statements about the words obtained
by deleting letters, which is compatible with Knuth equivalence (`List.KnuthEquiv.filter`).

For example, the restriction to `[1, 3)` of the tableau with rows `0 1` and `2` has `1` in the cell
`(0, 1)` and `2` in the cell `(1, 0)`. Its Knuth reading word is `2 1`, obtained from the word
`2 0 1` of the tableau.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.readingWord_restrict`: the Littlewood--Richardson reading
  word of a restriction.
* `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_restrict`: the Knuth reading word of a
  restriction.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.2, p. 428.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0.
  `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_restrict` is
  `EnumerativeCombinatorics.readingWord_restrictEntries` in
  `EnumerativeCombinatorics/YoungTableau/Evacuation/PermSharp.lean`, there for a filling of any
  finite set of cells.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

variable {inner outer μ ν : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {k l : ℕ} (hkl : k ≤ l) (hμ : T.splitShape k = μ) (hν : T.splitShape l = ν)

/-- A row of the reading word of a restriction consists of the letters of that row of the reading
word in the interval. -/
@[simp]
theorem rowReadingWord_restrict (i : ℕ) :
    (T.restrict hkl hμ hν).rowReadingWord i =
      (T.rowReadingWord i).filter (· ∈ Set.Ico k l) := by
  subst hμ hν
  have hmem (j : ℕ) := mem_splitShape_sdiff_splitShape (T := T) (k := k) (l := l) (c := (i, j))
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hmem
  have hcols : (List.range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).filter
        (fun j => T i j ∈ Set.Ico k l) =
      List.range' ((T.splitShape k).rowLen i)
        ((T.splitShape l).rowLen i - (T.splitShape k).rowLen i) := by
    refine ((List.pairwise_lt_range' (pos := one_pos)).filter _).eq_of_mem_iff
      (List.pairwise_lt_range' (pos := one_pos)) fun j => ?_
    grind
  rw [rowReadingWord_def, rowReadingWord_def, List.filter_reverse, List.filter_map]
  congr 1
  rw [← hcols]
  exact List.map_congr_left fun j hj => by grind

/-- **The reading word of a restriction** consists of the letters of the reading word in the
interval. -/
@[simp]
theorem readingWord_restrict :
    (T.restrict hkl hμ hν).readingWord = T.readingWord.filter (· ∈ Set.Ico k l) := by
  have hcol := YoungDiagram.colLen_le_of_le (hν ▸ T.splitShape_le l : ν ≤ outer) 0
  rw [← (T.restrict hkl hμ hν).flatMap_range_rowReadingWord hcol, readingWord_def,
    List.filter_flatMap]
  exact congrArg (List.flatMap · _) (funext (T.rowReadingWord_restrict hkl hμ hν))

/-- **The Knuth reading word of a restriction** consists of the letters of the Knuth reading word in
the interval. -/
@[simp]
theorem knuthReadingWord_restrict :
    (T.restrict hkl hμ hν).knuthReadingWord =
      T.knuthReadingWord.filter (· ∈ Set.Ico k l) := by
  simp only [knuthReadingWord_eq_reverse_readingWord, readingWord_restrict, List.filter_reverse]

end TauCeti.SkewSemistandardYoungTableau
