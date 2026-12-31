/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Map
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Standardize
public import TauCeti.Data.List.Standardize

/-!
# The Knuth reading word of a standard skew tableau

The Knuth reading word of a standard skew tableau `T` is that of its underlying semistandard
tableau, `T.toSemistandard.knuthReadingWord`: it reads the rows from the bottom row up, each from
left to right. For a tableau with `n` cells it is a permutation of the labels `0, …, n - 1`
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_perm_range`), so it is its own
standardization (`TauCeti.SkewStandardYoungTableau.stdWord_knuthReadingWord_toSemistandard`).

If the inner diagram is empty, then the word is the Knuth reading word of the list of rows
`TauCeti.StandardYoungTableau.toRows` of the corresponding standard Young tableau
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_botEquiv_symm`).

Reading commutes with standardization: the Knuth reading word of the standardization of a
semistandard skew tableau is the standardization `List.stdWord` of its Knuth reading word
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_toSemistandard_standardize`). The reason is
that equal entries of the tableau are read in the order in which standardization numbers them, from
left to right. The Littlewood--Richardson reading word meets them in the opposite order, so it does
not have this property: that of the one-row tableau `0 0` is `0 0`, with standardization `0 1`, and
that of its standardization is `1 0`.

Consequently a relabelling `TauCeti.SkewSemistandardYoungTableau.map` of the entries that is
strictly monotone on the inversions of the Knuth reading word does not change the standardization
(`TauCeti.SkewSemistandardYoungTableau.standardize_map`), and every tableau is such a relabelling of
its standardization
(`TauCeti.SkewSemistandardYoungTableau.exists_map_toSemistandard_standardize_eq`).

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

namespace TauCeti

namespace SkewStandardYoungTableau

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

/-- The Knuth reading word of a standard skew tableau is its own standardization. -/
@[simp]
theorem stdWord_knuthReadingWord_toSemistandard (T : SkewStandardYoungTableau inner outer) :
    T.toSemistandard.knuthReadingWord.stdWord = T.toSemistandard.knuthReadingWord :=
  stdWord_eq_self_iff.mpr <| by simpa using T.knuthReadingWord_toSemistandard_perm_range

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

end SkewStandardYoungTableau

namespace SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- **The Knuth reading word of the standardization of a skew tableau is the standardization of its
Knuth reading word.** -/
@[simp]
theorem knuthReadingWord_toSemistandard_standardize
    (T : SkewSemistandardYoungTableau inner outer) :
    T.standardize.toSemistandard.knuthReadingWord = T.knuthReadingWord.stdWord := by
  -- Both words read the same list of cells, along which the entries and the labels compare alike.
  let cells : List (ℕ × ℕ) := (range (outer.colLen 0)).reverse.flatMap fun i =>
    (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (Prod.mk i)
  have hread (U : SkewSemistandardYoungTableau inner outer) :
      U.knuthReadingWord = cells.map fun c => U c.1 c.2 := by
    simp [cells, knuthReadingWord_def, funext (rowKnuthReadingWord_def U), rowSegment_def, Ico,
      map_flatMap, Function.comp_def]
  have hmem {c} (hc : c ∈ cells) : c ∈ outer.cells \ inner.cells := by
    simp only [cells, mem_flatMap, mem_map, mem_range'_1] at hc
    obtain ⟨i, -, j, hj, rfl⟩ := hc
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have hcells : cells.Pairwise fun a b => b.1 < a.1 ∨ a.2 ≤ b.2 := by
    refine pairwise_flatMap.mpr ⟨fun i _ => ?_, pairwise_reverse.mpr <|
      pairwise_lt_range.imp fun {i i'} hi a ha b hb => ?_⟩
    · exact pairwise_map.mpr ((pairwise_lt_range' 1).imp fun h => .inr h.le)
    · obtain ⟨-, -, rfl⟩ := mem_map.mp ha
      obtain ⟨-, -, rfl⟩ := mem_map.mp hb
      exact .inl hi
  rw [← T.standardize.stdWord_knuthReadingWord_toSemistandard, hread, hread,
    stdWord_map_eq_stdWord_map_iff]
  refine hcells.imp_of_mem fun {a b} ha hb hab => ?_
  simpa only [SkewStandardYoungTableau.toSemistandard_apply _ ⟨a, hmem ha⟩,
    SkewStandardYoungTableau.toSemistandard_apply _ ⟨b, hmem hb⟩, Fin.val_fin_le] using
    T.standardize_le_standardize_iff_of_row_lt_or_col_le (a := ⟨a, hmem ha⟩) (b := ⟨b, hmem hb⟩) hab

/-- **A monotone relabelling of the entries that is strictly monotone on the inversions of the Knuth
reading word does not change the standardization.** -/
theorem standardize_map (T : SkewSemistandardYoungTableau inner outer) {f : ℕ → ℕ}
    (hf : Monotone f) (hT : T.knuthReadingWord.Pairwise fun a b => b < a → f b < f a) :
    (T.map f hf (map_lt_map_of_pairwise_knuthReadingWord hT)).standardize = T.standardize := by
  apply SkewStandardYoungTableau.toSemistandard_injective
  rw [← knuthReadingWord_inj, knuthReadingWord_toSemistandard_standardize,
    knuthReadingWord_toSemistandard_standardize, knuthReadingWord_map]
  exact (stdWord_map_eq_stdWord_iff hf).mpr hT

/-- **Destandardization by relabelling**: every semistandard skew tableau is obtained from its
standardization by a monotone relabelling of the entries, which is strictly monotone on the
inversions of the Knuth reading word. -/
theorem exists_map_toSemistandard_standardize_eq (T : SkewSemistandardYoungTableau inner outer) :
    ∃ (f : ℕ → ℕ) (hf : Monotone f) (h : T.standardize.toSemistandard.knuthReadingWord.Pairwise
      fun a b => b < a → f b < f a),
      T.standardize.toSemistandard.map f hf (map_lt_map_of_pairwise_knuthReadingWord h) = T := by
  obtain ⟨f, hf, h⟩ := T.knuthReadingWord.exists_monotone_map_stdWord_eq
  rw [← knuthReadingWord_toSemistandard_standardize] at h
  refine ⟨f, hf, (stdWord_map_eq_stdWord_iff hf).mp ?_, ?_⟩
  · rw [h, SkewStandardYoungTableau.stdWord_knuthReadingWord_toSemistandard,
      knuthReadingWord_toSemistandard_standardize]
  · rw [← knuthReadingWord_inj, knuthReadingWord_map, h]

/-- A tableau is its own standardization exactly when its entries are `0, …, n - 1`, each occurring
once, for `n` the number of cells. -/
theorem toSemistandard_standardize_eq_self_iff {T : SkewSemistandardYoungTableau inner outer} :
    T.standardize.toSemistandard = T ↔
      T.knuthReadingWord.Perm (range (outer.card - inner.card)) := by
  rw [← knuthReadingWord_inj, knuthReadingWord_toSemistandard_standardize, stdWord_eq_self_iff,
    length_knuthReadingWord]

end SkewSemistandardYoungTableau

end TauCeti
