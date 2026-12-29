/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.KnuthReadingWord
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic

/-!
# The Knuth reading word of a standard skew tableau

The Knuth reading word of a standard skew tableau `T` is that of its underlying semistandard
tableau, `T.toSemistandard.knuthReadingWord`: it reads the rows from the bottom row up, each from
left to right. For a tableau with `n` cells it is a permutation of the labels `0, …, n - 1`
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_perm_range`).

If the inner diagram is empty, then the word is the Knuth reading word of the list of rows
`TauCeti.StandardYoungTableau.toRows` of the corresponding standard Young tableau
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_botEquiv_symm`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Definition A1.1.5.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The case of an empty inner diagram
  corresponds to `EnumerativeCombinatorics.SkewFilling.readingWord_ofSSYT` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`.
-/

public section

namespace TauCeti.SkewStandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- **The Knuth reading word of a standard skew tableau is a permutation of its labels**
`0, …, n - 1`, for `n` the number of cells. -/
theorem knuthReadingWord_toSemistandard_perm_range (T : SkewStandardYoungTableau inner outer) :
    T.toSemistandard.knuthReadingWord.Perm (range (outer.card - inner.card)) := by
  rw [perm_iff_count]
  intro k
  rw [SkewSemistandardYoungTableau.count_knuthReadingWord, content_toSemistandard,
    nodup_range.count]
  simp only [mem_range]

/-- **The Knuth reading word of a standard Young tableau**, as a skew tableau with empty inner
diagram, is that of its list of rows. -/
theorem knuthReadingWord_toSemistandard_botEquiv_symm (T : StandardYoungTableau outer) :
    ((botEquiv outer).symm T).toSemistandard.knuthReadingWord =
      T.toRows.rowsKnuthReadingWord.map Fin.val := by
  rw [SkewSemistandardYoungTableau.knuthReadingWord_eq_rowsKnuthReadingWord,
    ← rowsKnuthReadingWord_map]
  refine congrArg _ (ext_getElem (by simp) fun i _ _ => ext_getElem (by simp) fun j hj _ => ?_)
  have hc : (i, j) ∈ outer := YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using hj)
  simpa using toSemistandard_botEquiv_symm_apply T ⟨(i, j), hc⟩

/-- The Knuth reading word of a standard skew tableau with empty inner diagram is that of the list
of rows of the corresponding standard Young tableau. -/
theorem knuthReadingWord_toSemistandard_eq_map_rowsKnuthReadingWord_toRows
    (T : SkewStandardYoungTableau ⊥ outer) :
    T.toSemistandard.knuthReadingWord =
      (botEquiv outer T).toRows.rowsKnuthReadingWord.map Fin.val := by
  rw [← knuthReadingWord_toSemistandard_botEquiv_symm, Equiv.symm_apply_apply]

end TauCeti.SkewStandardYoungTableau
