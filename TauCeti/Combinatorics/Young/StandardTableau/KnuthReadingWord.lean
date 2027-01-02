/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.KnuthEquiv
public import TauCeti.Combinatorics.Young.StandardTableau.Rows

/-!
# The Knuth reading word of a standard Young tableau

The Knuth reading word of a standard Young tableau `T` is `T.toRows.rowsKnuthReadingWord`: it reads
the rows from the bottom row up, each from left to right. It contains every label once
(`TauCeti.StandardYoungTableau.rowsKnuthReadingWord_toRows_perm`). So for a tableau with `n` cells
the word of natural numbers `T.toRows.rowsKnuthReadingWord.map Fin.val` is a permutation of
`0, …, n - 1` (`TauCeti.StandardYoungTableau.map_val_rowsKnuthReadingWord_toRows_perm`). The
analogue for standard skew tableaux is
`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_perm_range`.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
-/

public section

namespace TauCeti.StandardYoungTableau

open List

variable {μ : YoungDiagram}

/-- The reading word of a standard tableau contains every label once. -/
theorem rowsKnuthReadingWord_toRows_perm (T : StandardYoungTableau μ) :
    T.toRows.rowsKnuthReadingWord.Perm (finRange μ.card) :=
  (rowsKnuthReadingWord_perm_flatten _).trans T.flatten_toRows_perm

/-- The reading word of a standard tableau with `n` cells, as a word of natural numbers, is a
permutation of `0, …, n - 1`. -/
theorem map_val_rowsKnuthReadingWord_toRows_perm (T : StandardYoungTableau μ) :
    (T.toRows.rowsKnuthReadingWord.map Fin.val).Perm (range μ.card) := by
  simpa using T.rowsKnuthReadingWord_toRows_perm.map Fin.val

/-- Every natural number below the number of cells occurs once in the reading word of a standard
tableau. -/
theorem count_map_val_rowsKnuthReadingWord_toRows (T : StandardYoungTableau μ) {k : ℕ}
    (hk : k < μ.card) : (T.toRows.rowsKnuthReadingWord.map Fin.val).count k = 1 := by
  rw [T.map_val_rowsKnuthReadingWord_toRows_perm.count_eq]
  exact count_eq_one_of_mem nodup_range (mem_range.mpr hk)

end TauCeti.StandardYoungTableau
