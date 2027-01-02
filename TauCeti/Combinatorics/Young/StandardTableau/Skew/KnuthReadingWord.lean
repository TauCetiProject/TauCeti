/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Map
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Standardize
public import TauCeti.Data.List.Standardize

/-!
# The Knuth reading word of a standard skew tableau

The Knuth reading word of a standard skew tableau `T` is that of its underlying semistandard
tableau, `T.toSemistandard.knuthReadingWord`: it reads the rows from the bottom row up, each from
left to right. For a tableau with `n` cells it is a permutation of the labels `0, …, n - 1`
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_perm_range`), so it is its own
standardization (`TauCeti.SkewStandardYoungTableau.stdWord_knuthReadingWord_toSemistandard`).

A label `k` is a descent of `T` exactly when the word has `k + 1` before `k`
(`TauCeti.SkewStandardYoungTableau.mem_descents_iff_pair_sublist`), since it reads lower rows first.

If the inner diagram is empty, then the word is the Knuth reading word of the list of rows
`TauCeti.StandardYoungTableau.toRows` of the corresponding standard Young tableau
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_toSemistandard_botEquiv_symm`).

Reading commutes with standardization: the Knuth reading word of the standardization of a
semistandard skew tableau is the standardization `List.stdWord` of its Knuth reading word
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_toSemistandard_standardize`). The reason is
that equal entries of the tableau are read in the order in which standardization numbers them, from
left to right. The Littlewood--Richardson reading word meets them in the opposite order, so it does
not have this property: that of the one-row tableau `0 0` is `0 0`, with standardization `0 1`, and
that of its standardization is `1 0`. Conversely, the Knuth reading word of the destandardization
of a standard skew tableau along a monotone relabelling of its labels is obtained by relabelling
the letters of its word
(`TauCeti.SkewStandardYoungTableau.knuthReadingWord_destandardize`).

Consequently a relabelling `TauCeti.SkewSemistandardYoungTableau.map` of the entries that is
strictly monotone on the inversions of the Knuth reading word does not change the standardization
(`TauCeti.SkewSemistandardYoungTableau.standardize_map`), and every tableau is such a relabelling of
its standardization
(`TauCeti.SkewSemistandardYoungTableau.exists_map_toSemistandard_standardize_eq`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Definition A1.1.5, and Section A1.3, p. 431, for the descents.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The case of an empty inner diagram
  corresponds to `EnumerativeCombinatorics.SkewFilling.readingWord_ofSSYT` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`. The description of the
  descents follows `EnumerativeCombinatorics.add_one_mem_skewSytDescentSet_iff` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/DescentSet.lean`, where they are counted from
  `1`.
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

/-- The Knuth reading word of a standard skew tableau has no repeated letters. -/
@[simp]
theorem nodup_knuthReadingWord_toSemistandard (T : SkewStandardYoungTableau inner outer) :
    T.toSemistandard.knuthReadingWord.Nodup :=
  T.knuthReadingWord_toSemistandard_perm_range.nodup_iff.mpr nodup_range

/-- The Knuth reading word of a standard skew tableau is its own standardization. -/
@[simp]
theorem stdWord_knuthReadingWord_toSemistandard (T : SkewStandardYoungTableau inner outer) :
    T.toSemistandard.knuthReadingWord.stdWord = T.toSemistandard.knuthReadingWord :=
  stdWord_eq_self_iff.mpr <| by simpa using T.knuthReadingWord_toSemistandard_perm_range

/-- The label of a cell `c` of a standard skew tableau occurs in the Knuth reading word before that
of a cell `d` exactly when `c` is read first: it lies in a lower row than `d`, or in the same row to
the left of `d`. -/
theorem pair_sublist_knuthReadingWord_toSemistandard_iff (T : SkewStandardYoungTableau inner outer)
    {c d : ↥(outer.cells \ inner.cells)} :
    [(T c : ℕ), (T d : ℕ)] <+ T.toSemistandard.knuthReadingWord ↔
      d.val.1 < c.val.1 ∨ d.val.1 = c.val.1 ∧ c.val.2 < d.val.2 := by
  have hread {c d : ↥(outer.cells \ inner.cells)}
      (h : d.val.1 < c.val.1 ∨ d.val.1 = c.val.1 ∧ c.val.2 < d.val.2) :
      [(T c : ℕ), (T d : ℕ)] <+ T.toSemistandard.knuthReadingWord := by
    simpa using T.toSemistandard.pair_sublist_knuthReadingWord c.property d.property h
  refine ⟨fun h => ?_, hread⟩
  have hnodup := T.nodup_knuthReadingWord_toSemistandard
  have hne : c ≠ d := by
    rintro rfl
    exact nodup_iff_sublist.mp hnodup _ h
  by_contra hcd
  -- Otherwise `d` is read before `c`, but the word has no repeated letters.
  have h' := hread (c := d) (d := c) <| by
    have : c.val.1 = d.val.1 → c.val.2 ≠ d.val.2 := fun h₁ h₂ => hne (Subtype.ext (Prod.ext h₁ h₂))
    omega
  have heq := (hnodup.perm_iff_eq_of_sublist h h').mp (.swap ..)
  exact hne (T.bijective.injective (Fin.ext (cons.inj heq).1))

/-- **The descents of a standard skew tableau in terms of its Knuth reading word**: `k` is a descent
exactly when the word has `k + 1` before `k`. -/
theorem mem_descents_iff_pair_sublist {T : SkewStandardYoungTableau inner outer} {k : ℕ} :
    k ∈ T.descents ↔ [k + 1, k] <+ T.toSemistandard.knuthReadingWord := by
  have hcells {c d : ↥(outer.cells \ inner.cells)} (h : (T d : ℕ) = T c + 1) :
      (T c : ℕ) ∈ T.descents ↔ [(T d : ℕ), (T c : ℕ)] <+ T.toSemistandard.knuthReadingWord := by
    have := T.row_lt_iff_col_le h
    rw [T.mem_descents_iff_row_lt h, pair_sublist_knuthReadingWord_toSemistandard_iff]
    omega
  constructor
  · intro h
    obtain ⟨c, d, rfl, hd, -⟩ := mem_descents_iff_exists_cells.mp h
    exact hd ▸ (hcells hd).mp h
  · intro h
    have hk : k + 1 < outer.card - inner.card := by
      simpa using T.knuthReadingWord_toSemistandard_perm_range.mem_iff.mp (h.subset mem_cons_self)
    obtain ⟨c, hc⟩ := T.bijective.surjective ⟨k, by omega⟩
    obtain ⟨d, hd⟩ := T.bijective.surjective ⟨k + 1, hk⟩
    simpa [hc] using (hcells (c := c) (d := d) (by simp [hc, hd])).mpr (by simpa [hc, hd] using h)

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

/-- The Knuth reading word of the destandardization of `T` along `f` is the image under `f` of the
Knuth reading word of `T`. -/
@[simp]
theorem knuthReadingWord_destandardize (T : SkewStandardYoungTableau inner outer) {f : ℕ → ℕ}
    (hf : Monotone f) (hT : ∀ a b, T a < T b → f (T a) = f (T b) → a.val.2 < b.val.2) :
    (T.destandardize f hf hT).knuthReadingWord = T.toSemistandard.knuthReadingWord.map f :=
  SkewSemistandardYoungTableau.knuthReadingWord_eq_map_of_forall fun i j h₁ h₂ => by
    have hc : (i, j) ∈ outer.cells \ inner.cells := by simpa using And.intro h₂ h₁
    exact (destandardize_apply ⟨(i, j), hc⟩).trans
      (congrArg f (toSemistandard_apply T ⟨(i, j), hc⟩).symm)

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
  rw [← T.standardize.stdWord_knuthReadingWord_toSemistandard,
    knuthReadingWord_eq_map_skewReadingCells, knuthReadingWord_eq_map_skewReadingCells,
    stdWord_map_eq_stdWord_map_iff]
  refine (inner.pairwise_skewReadingCells outer).imp_of_mem fun {a b} ha hb hab => ?_
  rw [YoungDiagram.mem_skewReadingCells] at ha hb
  simpa only [SkewStandardYoungTableau.toSemistandard_apply _ ⟨a, ha⟩,
    SkewStandardYoungTableau.toSemistandard_apply _ ⟨b, hb⟩, Fin.val_fin_le] using
    T.standardize_le_standardize_iff_of_row_lt_or_col_le (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
      (hab.imp_right fun h => h.2.le)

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
