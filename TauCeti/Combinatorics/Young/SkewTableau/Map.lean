/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.KnuthReadingWord

/-!
# Relabelling the entries of a skew tableau

Applying a monotone map `f : ℕ → ℕ` to the entries of a semistandard skew tableau `T` keeps the rows
weakly increasing, but two entries of one column may get the same image. If the columns stay
strictly increasing, then `TauCeti.SkewSemistandardYoungTableau.map` is the relabelled tableau. Its
Knuth reading word is the image of that of `T`
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_map`).

The columns stay strictly increasing if `f` is strictly monotone on the inversions of the Knuth
reading word of `T`, the pairs of a letter and a smaller letter after it
(`TauCeti.SkewSemistandardYoungTableau.map_lt_map_of_pairwise_knuthReadingWord`): a column is read
from bottom to top, so any two of its entries form an inversion. This condition is stronger: a
constant `f` satisfies it only if the word is weakly increasing, but the image of the tableau of
shape `(2, 1) / (1)` with rows `· 0` and `1` is semistandard. The relabelling is compatible with
insertion, jeu de taquin and standardization under the stronger condition.

For example, `f 0 = f 1 = 0` and `f 2 = 1` take the standard tableau with rows `0 1` and `2` to the
tableau with rows `0 0` and `1`; the image of the standard tableau with rows `0 2` and `1` is not
semistandard.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.map`: the relabelling of a skew tableau.

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The relabelling of a standard skew tableau
  by the rows of the row-superstandard tableau is
  `EnumerativeCombinatorics.blockIndexTableau` there, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StandardizationJdt.lean`.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- The **relabelling** of a semistandard skew tableau `T` by a monotone map `f`, applied to every
entry in the skew shape. The columns have to stay strictly increasing. -/
def map (T : SkewSemistandardYoungTableau inner outer) (f : ℕ → ℕ) (hf : Monotone f)
    (hcol : ∀ ⦃i₁ i₂ j : ℕ⦄, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
      f (T i₁ j) < f (T i₂ j)) :
    SkewSemistandardYoungTableau inner outer where
  entry i j := if (i, j) ∈ outer.cells \ inner.cells then f (T i j) else 0
  le := T.le
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩) h₁ h₂
    simpa only [m₁, m₂, ite_true] using hf (T.row_weak hj h₂)
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
    simpa only [m₁, m₂, ite_true] using hcol hi h₁ h₂
  zeros_inner' h := by simp [h]
  zeros' h := by simp [h]

/-- A map that is strictly monotone on the inversions of the Knuth reading word of a tableau keeps
the columns strictly increasing. -/
theorem map_lt_map_of_pairwise_knuthReadingWord {T : SkewSemistandardYoungTableau inner outer}
    {f : ℕ → ℕ} (hT : T.knuthReadingWord.Pairwise fun a b => b < a → f b < f a) ⦃i₁ i₂ j : ℕ⦄
    (hi : i₁ < i₂) (h₁ : (i₁, j) ∉ inner) (h₂ : (i₂, j) ∈ outer) : f (T i₁ j) < f (T i₂ j) := by
  obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
  exact pairwise_pair.mp (hT.sublist (T.pair_sublist_knuthReadingWord m₂ m₁ (.inl hi)))
    (T.col_strict hi h₁ h₂)

section

variable (T : SkewSemistandardYoungTableau inner outer) {f : ℕ → ℕ} (hf : Monotone f)
  (hcol : ∀ ⦃i₁ i₂ j : ℕ⦄, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer → f (T i₁ j) < f (T i₂ j))

/-- The entries of the relabelled tableau: the images of the entries of `T` in the skew shape, and
`0` off it. -/
@[grind =]
theorem map_apply (i j : ℕ) :
    T.map f hf hcol i j = if (i, j) ∈ outer.cells \ inner.cells then f (T i j) else 0 := (rfl)

/-- The entry of the relabelled tableau in a cell of the skew shape. -/
@[simp]
theorem map_apply_of_mem_sdiff {i j : ℕ} (h : (i, j) ∈ outer.cells \ inner.cells) :
    T.map f hf hcol i j = f (T i j) := by
  rw [map_apply, ite_eq_left h]

/-- The word of a row of the relabelled tableau is the relabelled word of the row. -/
@[simp]
theorem rowKnuthReadingWord_map (i : ℕ) :
    (T.map f hf hcol).rowKnuthReadingWord i = (T.rowKnuthReadingWord i).map f := by
  refine ext_getElem (by simp) fun k hk _ => ?_
  have : (i, inner.rowLen i + k) ∈ outer.cells \ inner.cells := by
    rw [length_rowKnuthReadingWord] at hk
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  simp [map_apply_of_mem_sdiff _ _ _ this]

/-- The word of a row of the relabelled tableau, read from right to left, is the relabelled word of
the row. -/
@[simp]
theorem rowReadingWord_map (i : ℕ) :
    (T.map f hf hcol).rowReadingWord i = (T.rowReadingWord i).map f := by
  rw [← reverse_rowKnuthReadingWord, rowKnuthReadingWord_map, ← map_reverse,
    reverse_rowKnuthReadingWord]

/-- **The Knuth reading word of the relabelled tableau is the relabelled Knuth reading word.** -/
@[simp]
theorem knuthReadingWord_map :
    (T.map f hf hcol).knuthReadingWord = T.knuthReadingWord.map f := by
  simp [knuthReadingWord_def, map_flatMap, funext (T.rowKnuthReadingWord_map hf hcol)]

/-- The Littlewood–Richardson reading word of the relabelled tableau is the relabelled reading
word. -/
@[simp]
theorem readingWord_map : (T.map f hf hcol).readingWord = T.readingWord.map f := by
  rw [← reverse_knuthReadingWord, knuthReadingWord_map, ← map_reverse, reverse_knuthReadingWord]

/-- The letters of the relabelled tableau are the images of the letters of the tableau, with
multiplicity. -/
@[simp]
theorem content_map : (T.map f hf hcol).content = T.content.mapDomain f := by
  apply Finsupp.orderIsoMultiset.injective
  rw [Finsupp.coe_orderIsoMultiset, ← coe_knuthReadingWord, knuthReadingWord_map,
    ← Finsupp.toMultiset_map, ← coe_knuthReadingWord, Multiset.map_coe]

/-- Relabelling by the identity changes nothing. -/
@[simp]
protected theorem map_id : T.map id monotone_id (fun _ _ _ => T.col_strict) = T := by
  rw [← knuthReadingWord_inj, knuthReadingWord_map, List.map_id]

/-- Relabelling twice is relabelling by the composite. -/
@[simp]
protected theorem map_map {g : ℕ → ℕ} (hg : Monotone g)
    (hcol' : ∀ ⦃i₁ i₂ j : ℕ⦄, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
      g (T.map f hf hcol i₁ j) < g (T.map f hf hcol i₂ j)) :
    (T.map f hf hcol).map g hg hcol' = T.map (g ∘ f) (hg.comp hf) fun i₁ i₂ j hi h₁ h₂ => by
      obtain ⟨m₁, m₂⟩ := YoungDiagram.mem_cells_sdiff_of_le
        (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
      simpa only [map_apply_of_mem_sdiff _ _ _ m₁, map_apply_of_mem_sdiff _ _ _ m₂,
        Function.comp_apply] using hcol' hi h₁ h₂ := by
  rw [← knuthReadingWord_inj, knuthReadingWord_map, knuthReadingWord_map, knuthReadingWord_map,
    List.map_map]

end

end TauCeti.SkewSemistandardYoungTableau
