/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Triangle
public import TauCeti.Combinatorics.Young.StandardTableau.KnuthReadingWord
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Slide

import TauCeti.Combinatorics.Young.Schensted.ReverseComplement
import TauCeti.Data.List.Intervals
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

The labels of `T` in `[k, j)` form a skew tableau, and `T.shapeTriangle k j` is also the shape of
its rectification (`TauCeti.StandardYoungTableau.rectify_restrict_botEquiv_symm_fst`).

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

/-- The upper index may be replaced by its minimum with any bound of the number of cells. -/
theorem shapeTriangle_min_right (T : StandardYoungTableau μ) {l : ℕ} (hl : μ.card ≤ l) (k j : ℕ) :
    T.shapeTriangle k (min j l) = T.shapeTriangle k j := by
  obtain h | h := le_total j l
  · rw [min_eq_left h]
  · rw [min_eq_right h, shapeTriangle_of_card_le _ hl, shapeTriangle_of_card_le _ (hl.trans h)]

/-- **The first row of the triangle**: the diagram at `(0, j)` consists of the cells labelled
below `j`. -/
theorem shapeTriangle_zero_left (T : StandardYoungTableau μ) (j : ℕ) :
    T.shapeTriangle 0 j = ((SkewStandardYoungTableau.botEquiv μ).symm T).initialDiagram j := by
  have hrowLen (r : ℕ) : (T.shapeTriangle 0 j).rowLen r =
      (T.toRows.getD r []).countP fun a => a.val < j := by
    have hrow : (T.toRows.map (map Fin.val)).getD r [] = (T.toRows.getD r []).map Fin.val := by
      simpa only [map_nil] using getD_map (l := T.toRows) (d := []) (n := r) (map Fin.val)
    rw [shapeTriangle_def, rowLen_shapeTriangle_zero_left,
      robinsonSchensted_map_of_strictMono Fin.val_strictMono,
      T.isTableauRows_toRows.robinsonSchensted_rowsKnuthReadingWord, hrow, countP_map]
    simp only [Function.comp_def]
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrowLen]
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

/-- If `j` is at least the number of cells, the diagram at `(0, j)` is the shape of the tableau. In
particular this is the diagram at the corner of the triangle. -/
@[simp]
theorem shapeTriangle_zero_left_of_card_le (T : StandardYoungTableau μ) (hj : μ.card ≤ j) :
    T.shapeTriangle 0 j = μ := by
  rw [shapeTriangle_zero_left,
    SkewStandardYoungTableau.initialDiagram_eq_outer _ ((Nat.sub_le _ _).trans hj)]

/-- If `k ≤ j` and `j` is a label, raising the upper bound of the interval `[k, j)` to `j + 1` adds
one cell. -/
theorem shapeTriangle_covBy_succ_right (T : StandardYoungTableau μ) (hkj : k ≤ j)
    (hj : j < μ.card) : T.shapeTriangle k j ⋖ T.shapeTriangle k (j + 1) :=
  List.shapeTriangle_covBy_succ_right hkj (T.count_map_val_rowsKnuthReadingWord_toRows hj)

/-- If `k < j` and `k` is a label, raising the lower bound of the interval `[k, j)` to `k + 1`
removes one cell. -/
theorem shapeTriangle_succ_left_covBy (T : StandardYoungTableau μ) (hkj : k < j)
    (hk : k < μ.card) : T.shapeTriangle (k + 1) j ⋖ T.shapeTriangle k j :=
  List.shapeTriangle_succ_left_covBy hkj (T.count_map_val_rowsKnuthReadingWord_toRows hk)

/-- **The local rule for the triangle of a standard tableau**: if `k < j` are labels, the diagrams
strictly between those at `(k + 1, j)` and `(k, j + 1)` are exactly the diagrams at `(k, j)` and
`(k + 1, j + 1)`, which may coincide. -/
theorem covBy_and_covBy_shapeTriangle_iff (T : StandardYoungTableau μ) (hkj : k < j)
    (hj : j < μ.card) (κ : YoungDiagram) :
    T.shapeTriangle (k + 1) j ⋖ κ ∧ κ ⋖ T.shapeTriangle k (j + 1) ↔
      κ = T.shapeTriangle k j ∨ κ = T.shapeTriangle (k + 1) (j + 1) :=
  List.covBy_and_covBy_shapeTriangle_iff hkj
    (T.count_map_val_rowsKnuthReadingWord_toRows (hkj.trans hj))
    (T.count_map_val_rowsKnuthReadingWord_toRows hj) κ

/-- The diagram at `(k, j)` has one cell for each label in `[k, j)`. -/
@[simp]
theorem card_shapeTriangle (T : StandardYoungTableau μ) (k j : ℕ) :
    (T.shapeTriangle k j).card = min j μ.card - k := by
  rw [shapeTriangle_def, List.card_shapeTriangle, countP_map,
    T.rowsKnuthReadingWord_toRows_perm.countP_eq, countP_eq_length_filter]
  simpa [Function.comp_def, min_comm] using congrArg length (filter_finRange_map_val μ.card k j)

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

/-- **A standard tableau, together with its shape, is determined by the first row of its triangle of
shapes.** -/
theorem sigma_eq_iff_forall_shapeTriangle_zero_left_eq {P Q : Σ μ, StandardYoungTableau μ} :
    P = Q ↔ ∀ j, P.2.shapeTriangle 0 j = Q.2.shapeTriangle 0 j := by
  refine ⟨fun h _ => h ▸ rfl, fun h => ?_⟩
  obtain ⟨μ, T⟩ := P
  obtain ⟨ν, U⟩ := Q
  obtain rfl : μ = ν := by
    simpa [shapeTriangle_zero_left_of_card_le] using h (max μ.card ν.card)
  exact congrArg _ (eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j _ => h j)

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

/-! ### The rectification of the labels in an interval -/

namespace TauCeti.SkewStandardYoungTableau

open List

variable {inner outer κ ν : YoungDiagram} {k l : ℕ}

/-- **The triangle of shapes of the rectification of the labels in `[k, l)`**, lowered by `k`, is
the part with indices in `[k, l]` of the triangle of the rectification of the whole tableau, moved
by `k` in both directions. -/
@[simp]
theorem shapeTriangle_rectify_restrict (T : SkewStandardYoungTableau inner outer) (hkl : k ≤ l)
    (hκ : T.initialDiagram k = κ) (hν : T.initialDiagram l = ν) (i j : ℕ) :
    (T.restrict hkl hκ hν).rectify.2.shapeTriangle i j =
      T.rectify.2.shapeTriangle (i + k) (min (j + k) l) := by
  have hword : (T.restrict hkl hκ hν).toSemistandard.knuthReadingWord.map (· + k) =
      T.toSemistandard.knuthReadingWord.filter fun x => k ≤ x ∧ x < l := by
    simp only [knuthReadingWord_toSemistandard_restrict, map_map, Set.mem_Ico]
    refine (map_congr_left fun x hx => ?_).trans (map_id _)
    simp only [mem_filter, decide_eq_true_eq] at hx
    exact Nat.sub_add_cancel hx.2.1
  rw [StandardYoungTableau.shapeTriangle_def, StandardYoungTableau.shapeTriangle_def,
    (knuthEquiv_rowsKnuthReadingWord_toRows_rectify _).shapeTriangle_eq,
    (knuthEquiv_rowsKnuthReadingWord_toRows_rectify _).shapeTriangle_eq]
  simpa only [shapeTriangle_map_add, shapeTriangle_filter_Ico, Nat.add_sub_cancel,
    max_eq_left (Nat.le_add_left k i)] using
    congrArg (List.shapeTriangle · (i + k) (j + k)) hword

/-- **The shape of the rectification of the labels in `[k, l)`** is the diagram at `(k, l)` in the
triangle of shapes of the rectification of the whole tableau. -/
theorem rectify_restrict_fst (T : SkewStandardYoungTableau inner outer) (hkl : k ≤ l)
    (hκ : T.initialDiagram k = κ) (hν : T.initialDiagram l = ν) :
    (T.restrict hkl hκ hν).rectify.1 = T.rectify.2.shapeTriangle k l := by
  rw [← StandardYoungTableau.shapeTriangle_zero_left_of_card_le (T.restrict hkl hκ hν).rectify.2
      (Nat.le_add_right _ l),
    shapeTriangle_rectify_restrict, Nat.zero_add, min_eq_right (by omega)]

end TauCeti.SkewStandardYoungTableau

namespace TauCeti.StandardYoungTableau

/-- **The diagram at `(k, l)` in the triangle of shapes is the shape of the rectification of the
labels in `[k, l)`.** -/
theorem rectify_restrict_botEquiv_symm_fst {μ κ ν : YoungDiagram} {k l : ℕ}
    (T : StandardYoungTableau μ) (hkl : k ≤ l)
    (hκ : ((SkewStandardYoungTableau.botEquiv μ).symm T).initialDiagram k = κ)
    (hν : ((SkewStandardYoungTableau.botEquiv μ).symm T).initialDiagram l = ν) :
    (((SkewStandardYoungTableau.botEquiv μ).symm T).restrict hkl hκ hν).rectify.1 =
      T.shapeTriangle k l := by
  rw [SkewStandardYoungTableau.rectify_restrict_fst, SkewStandardYoungTableau.rectify_bot,
    Equiv.apply_symm_apply]

end TauCeti.StandardYoungTableau
