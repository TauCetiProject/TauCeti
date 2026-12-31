/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Triangle
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain

import Mathlib.Data.List.Intervals
import TauCeti.Combinatorics.Young.Schensted.ReverseComplement
import TauCeti.Data.List.TakeDrop

/-!
# The triangle of shapes of a standard tableau

For a standard tableau `T` with `n` cells, labelled `0, …, n - 1`, let `T.shapeTriangle k j` be the
shape of the insertion tableau of the entries of `T` in the interval `[k, j)`, read row by row from
the bottom row to the top row. This is `List.shapeTriangle` of the reading word of `T`. The diagrams
with `k = 0` consist of the cells labelled below `j`
(`TauCeti.StandardYoungTableau.shapeTriangle_zero_left`), and they determine `T`. For
`0 ≤ k ≤ j ≤ n` neighbouring diagrams differ by one cell, and each unit square above the diagonal
satisfies the local rule
(`TauCeti.StandardYoungTableau.covBy_and_covBy_shapeTriangle_iff`).

The main result is `TauCeti.StandardYoungTableau.existsUnique_shapeTriangle_reflect`: exactly one
standard tableau of the shape of `T` has the triangle of `T` reflected by `(k, j) ↦ (n - j, n - k)`.
It is the insertion tableau of the reverse complement of the reading word of `T`
(`TauCeti.StandardYoungTableau.forall_shapeTriangle_eq_reflect_iff`). Reflection of the
triangle is Fomin's description of Schützenberger's evacuation of tableaux.

## Main definitions

* `TauCeti.StandardYoungTableau.shapeTriangle`: the triangle of shapes of a standard tableau.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999), Appendix 1
  by S. Fomin, pp. 425--428 (the triangle, evacuation and the reverse complement).
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The insertion tableau of the reverse
  complement is used here as in `EnumerativeCombinatorics.rsk_permSharp` and
  `EnumerativeCombinatorics.ofRows_rsk_permSharp_fst` of
  `EnumerativeCombinatorics/YoungTableau/Evacuation/PermSharpRSK.lean`, which identify it with
  the evacuation of the insertion tableau. There evacuation is defined by slides; here the reflected
  triangle characterizes the tableau.
-/

public section

namespace TauCeti.StandardYoungTableau

open List

variable {μ : YoungDiagram} {k j : ℕ}

/-- The **triangle of shapes** of a standard tableau: the shape of the insertion tableau of the
entries in the interval `[k, j)`, listed in the order of the reading word of the tableau. -/
def shapeTriangle (T : StandardYoungTableau μ) (k j : ℕ) : YoungDiagram :=
  (T.toRows.rowsKnuthReadingWord.map Fin.val).shapeTriangle k j

/-- The defining equation of the triangle of shapes of a standard tableau. -/
theorem shapeTriangle_def (T : StandardYoungTableau μ) (k j : ℕ) : T.shapeTriangle k j =
    (T.toRows.rowsKnuthReadingWord.map Fin.val).shapeTriangle k j := (rfl)

/-- The reading word of a standard tableau contains every label once. -/
theorem rowsKnuthReadingWord_toRows_perm (T : StandardYoungTableau μ) :
    T.toRows.rowsKnuthReadingWord.Perm (finRange μ.card) :=
  (rowsKnuthReadingWord_perm_flatten _).trans T.flatten_toRows_perm

/-- The labels of a standard tableau with `n` cells, in reading order, are `0, …, n - 1`. -/
private theorem map_val_readingWord_perm (T : StandardYoungTableau μ) :
    (T.toRows.rowsKnuthReadingWord.map Fin.val).Perm (range μ.card) := by
  simpa using T.rowsKnuthReadingWord_toRows_perm.map Fin.val

/-- On and below the diagonal, the triangle of shapes consists of empty diagrams. -/
@[simp]
theorem shapeTriangle_of_le (T : StandardYoungTableau μ) (h : j ≤ k) :
    T.shapeTriangle k j = ⊥ :=
  List.shapeTriangle_of_le _ h

/-- Beyond the number of cells, the triangle of shapes does not depend on `j`. -/
theorem shapeTriangle_of_card_le (T : StandardYoungTableau μ) (hj : μ.card ≤ j) :
    T.shapeTriangle k j = T.shapeTriangle k μ.card := by
  rw [shapeTriangle_def, shapeTriangle_def]
  exact shapeTriangle_of_forall_lt (by simp) hj

/-- **The first row of the triangle**: the diagram at `(0, j)` consists of the cells labelled
below `j`. -/
theorem shapeTriangle_zero_left (T : StandardYoungTableau μ) (j : ℕ) :
    T.shapeTriangle 0 j = ((SkewStandardYoungTableau.botEquiv μ).symm T).initialDiagram j := by
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    shapeTriangle_def, rowLen_shapeTriangle_zero_left,
    robinsonSchensted_map_of_strictMono Fin.val_strictMono,
    T.isTableauRows_toRows.robinsonSchensted_rowsKnuthReadingWord,
    ← map_nil (f := Fin.val), getD_map, countP_map]
  have hlen : (T.toRows.getD r []).length = μ.rowLen r := by simp
  by_cases hc : (r, c) ∈ μ
  · have hrow : (T.toRows.getD r []).Pairwise fun a b => b.val < j → a.val < j :=
      (T.isTableauRows_toRows.sortedLE_getD r).pairwise.imp fun hab hb =>
        (Fin.val_le_of_le hab).trans_lt hb
    have hcell : (r, c) ∈ μ.cells \ (⊥ : YoungDiagram).cells := by simpa using hc
    have hget := T.getElem?_getD_getElem?_toRows ⟨(r, c), hc⟩
    rw [← getD_eq_getElem?_getD, List.getElem?_eq_some_iff] at hget
    obtain ⟨h, hget⟩ := hget
    rw [lt_countP_iff_getElem (by simpa using hrow) h, hget,
      SkewStandardYoungTableau.coe_mem_initialDiagram ⟨_, hcell⟩,
      SkewStandardYoungTableau.botEquiv_symm_apply_val]
    simp
  · refine iff_of_false (fun h => hc ?_) fun h =>
      hc (SkewStandardYoungTableau.initialDiagram_le _ j h)
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (hlen ▸ h.trans_le countP_le_length)

/-- A cell belongs to the diagram at `(0, j)` exactly when its label is below `j`. -/
@[simp]
theorem mem_shapeTriangle_zero_left {T : StandardYoungTableau μ} {c : ℕ × ℕ} :
    c ∈ T.shapeTriangle 0 j ↔ ∃ hc : c ∈ μ, (T ⟨c, hc⟩ : ℕ) < j := by
  simp only [shapeTriangle_zero_left, SkewStandardYoungTableau.mem_initialDiagram,
    SkewStandardYoungTableau.botEquiv_symm_apply_val, YoungDiagram.notMem_bot, false_or]
  simp

/-- The diagram at the corner of the triangle is the shape of the tableau. -/
@[simp]
theorem shapeTriangle_zero_card (T : StandardYoungTableau μ) : T.shapeTriangle 0 μ.card = μ := by
  rw [shapeTriangle_zero_left, SkewStandardYoungTableau.initialDiagram_eq_outer _ (Nat.sub_le _ _)]

/-- Every label below the number of cells occurs once in the reading word. -/
private theorem count_map_val_readingWord (T : StandardYoungTableau μ) (hk : k < μ.card) :
    (T.toRows.rowsKnuthReadingWord.map Fin.val).count k = 1 := by
  rw [T.map_val_readingWord_perm.count_eq]
  exact count_eq_one_of_mem nodup_range (mem_range.mpr hk)

/-- If `k ≤ j` and `j` is a label, raising the upper bound of the interval `[k, j)` to `j + 1` adds
one cell. -/
theorem shapeTriangle_covBy_succ_right (T : StandardYoungTableau μ) (hkj : k ≤ j)
    (hj : j < μ.card) : T.shapeTriangle k j ⋖ T.shapeTriangle k (j + 1) :=
  List.shapeTriangle_covBy_succ_right hkj (T.count_map_val_readingWord hj)

/-- If `k < j` and `j` is at most the number of cells, raising the lower bound of the interval
`[k, j)` to `k + 1` removes one cell. -/
theorem shapeTriangle_succ_left_covBy (T : StandardYoungTableau μ) (hkj : k < j)
    (hj : j ≤ μ.card) : T.shapeTriangle (k + 1) j ⋖ T.shapeTriangle k j :=
  List.shapeTriangle_succ_left_covBy hkj (T.count_map_val_readingWord (hkj.trans_le hj))

/-- **The local rule for the triangle of a standard tableau**: if `k < j` are labels, the diagrams
strictly between those at `(k + 1, j)` and `(k, j + 1)` are exactly the diagrams at `(k, j)` and
`(k + 1, j + 1)`, which may coincide. -/
theorem covBy_and_covBy_shapeTriangle_iff (T : StandardYoungTableau μ) (hkj : k < j)
    (hj : j < μ.card) (κ : YoungDiagram) :
    T.shapeTriangle (k + 1) j ⋖ κ ∧ κ ⋖ T.shapeTriangle k (j + 1) ↔
      κ = T.shapeTriangle k j ∨ κ = T.shapeTriangle (k + 1) (j + 1) :=
  List.covBy_and_covBy_shapeTriangle_iff hkj
    (T.count_map_val_readingWord (hkj.trans hj))
    (T.count_map_val_readingWord hj) κ

/-- The diagram at `(k, j)` has one cell for each label in `[k, j)`. -/
@[simp]
theorem card_shapeTriangle (T : StandardYoungTableau μ) (k j : ℕ) :
    (T.shapeTriangle k j).card = min j μ.card - k := by
  rw [shapeTriangle_def, List.card_shapeTriangle, T.map_val_readingWord_perm.countP_eq,
    countP_eq_length_filter, ← Ico.zero_bot]
  simp only [Bool.decide_and, ← filter_filter, Ico.filter_lt, Ico.filter_le, Ico.length]
  omega

/-- **A standard tableau is determined by the first row of its triangle of shapes.** -/
theorem eq_iff_forall_shapeTriangle_zero_left_eq {T U : StandardYoungTableau μ} :
    T = U ↔ ∀ j < μ.card, T.shapeTriangle 0 j = U.shapeTriangle 0 j := by
  refine ⟨fun h _ _ => h ▸ rfl, fun h => ?_⟩
  refine (SkewStandardYoungTableau.botEquiv μ).symm.injective <|
    SkewStandardYoungTableau.initialDiagram_injective <| funext fun j => ?_
  rw [← shapeTriangle_zero_left, ← shapeTriangle_zero_left]
  obtain hj | hj := lt_or_ge j μ.card
  · exact h j hj
  · simp [shapeTriangle_of_card_le _ hj]

/-- The insertion tableau of the reverse complement of the reading word of `T` is a standard tableau
of the shape of `T`. -/
private theorem exists_toRows_eq_robinsonSchensted (T : StandardYoungTableau μ) :
    ∃ E : StandardYoungTableau μ,
      E.toRows = (robinsonSchensted (T.toRows.rowsKnuthReadingWord.map Fin.rev).reverse).1 := by
  refine exists_toRows_eq_iff.mpr ⟨isTableauRows_robinsonSchensted_fst _, ?_, ?_⟩
  · rw [← rowLens_wordShape,
      wordShape_reverse_map_of_strictAntiOn (Fin.rev_strictAnti.strictAntiOn _),
      rowLens_wordShape, T.isTableauRows_toRows.robinsonSchensted_rowsKnuthReadingWord,
      map_length_toRows]
  · exact (flatten_robinsonSchensted_fst_perm _).trans <| (reverse_perm _).trans <|
      (T.rowsKnuthReadingWord_toRows_perm.map _).trans Fin.revPerm.map_finRange_perm

/-- The insertion tableau of the reverse complement of the reading word of `T` has the reflected
triangle, without bounds on `k` and `j`. -/
theorem shapeTriangle_eq_reflect_of_toRows_eq {T E : StandardYoungTableau μ}
    (hE : E.toRows = (robinsonSchensted (T.toRows.rowsKnuthReadingWord.map Fin.rev).reverse).1)
    (k j : ℕ) : E.shapeTriangle k j = T.shapeTriangle (μ.card - j) (μ.card - k) := by
  have hval : (T.toRows.rowsKnuthReadingWord.map Fin.rev).reverse.map Fin.val =
      ((T.toRows.rowsKnuthReadingWord.map Fin.val).map (μ.card - 1 - ·)).reverse := by
    rw [map_reverse, map_map, map_map]
    exact congrArg _ (map_congr_left fun x _ => by
      simp only [Function.comp_apply, Fin.val_rev]
      omega)
  rw [shapeTriangle_def, hE, shapeTriangle_def,
    ← ((knuthEquiv_rowsKnuthReadingWord_robinsonSchensted _).map
      Fin.val_strictMono).shapeTriangle_eq, hval, shapeTriangle_reverse_map_sub (by simp)]

/-- **The tableau with the reflected triangle**: the triangle of `E` is the reflection of the
triangle of `T` exactly when `E` is the insertion tableau of the reverse complement of the reading
word of `T`. -/
theorem forall_shapeTriangle_eq_reflect_iff {T E : StandardYoungTableau μ} :
    (∀ k j, k ≤ j → j ≤ μ.card →
        E.shapeTriangle k j = T.shapeTriangle (μ.card - j) (μ.card - k)) ↔
      E.toRows = (robinsonSchensted (T.toRows.rowsKnuthReadingWord.map Fin.rev).reverse).1 := by
  refine ⟨fun h => ?_, fun hE k j _ _ => shapeTriangle_eq_reflect_of_toRows_eq hE k j⟩
  obtain ⟨F, hF⟩ := T.exists_toRows_eq_robinsonSchensted
  have hEF : E = F := eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j hj => by
    rw [h 0 j j.zero_le hj.le, shapeTriangle_eq_reflect_of_toRows_eq hF]
  rw [hEF, hF]

/-- **Reflection of the triangle of shapes**: there is exactly one standard tableau of the shape of
`T` whose triangle is the reflection of the triangle of `T`. -/
theorem existsUnique_shapeTriangle_reflect (T : StandardYoungTableau μ) :
    ∃! E : StandardYoungTableau μ, ∀ k j, k ≤ j → j ≤ μ.card →
      E.shapeTriangle k j = T.shapeTriangle (μ.card - j) (μ.card - k) := by
  simp only [forall_shapeTriangle_eq_reflect_iff]
  obtain ⟨E, hE⟩ := T.exists_toRows_eq_robinsonSchensted
  exact ⟨E, hE, fun F hF => toRows_injective (hF.trans hE.symm)⟩

end TauCeti.StandardYoungTableau
