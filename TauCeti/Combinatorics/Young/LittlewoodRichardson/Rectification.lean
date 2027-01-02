/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.SkewTableau.RecordingWord
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Rectification

/-!
# Littlewood--Richardson coefficients count tableaux with a given rectification

The Littlewood--Richardson tableaux of shape `λ / μ` and content `ν` are the semistandard tableaux
of shape `λ / μ` whose rectification is the highest-weight tableau of shape `ν`, with the letter `i`
in every cell of row `i`
(`TauCeti.SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff`). Since the number of tableaux
of shape `λ / μ` with a given rectification depends only on the shape of the rectification, **the
Littlewood--Richardson coefficient `Nat.card (LRTableau μ λ ν)` is the number of tableaux of shape
`λ / μ` with rectification `U`, for every tableau `U` of shape `ν`**
(`TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`).

If `U` is standard, so are the tableaux with rectification `U`, and the coefficient is a number of
standard tableaux (`TauCeti.SkewStandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`).
Grouping all standard tableaux of shape `λ / μ` by their rectification gives
`f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`
(`YoungDiagram.card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount`).

For the row-superstandard tableau `P_ν`, which numbers the cells of `ν` row by row, the count is
realized by standardization. The standardization of the highest-weight tableau of shape `ν` is `P_ν`
(`TauCeti.LRTableau.standardize_highestWeight`), and standardization is a bijection from the
Littlewood--Richardson tableaux of shape `λ / μ` and content `ν` onto the standard tableaux of shape
`λ / μ` that rectify to `P_ν` (`TauCeti.LRTableau.standardizeEquiv`). A standard tableau `T`
rectifying to `P_ν` is recovered from the tableau `L` obtained by replacing each label of `T` by its
row in `P_ν`: restricted to the labels of one row of `P_ν`, the Knuth reading word of `T` is Knuth
equivalent to an increasing word, hence increasing, so these labels increase from left to right in
`T` and `L` is semistandard with standardization `T`. Conversely, standardization relabels the
insertion tableau of a reading word compatibly with this replacement.

For example, let `λ = (3, 2, 1)` and `μ = (2, 1)`. The six standard tableaux of shape `λ / μ` have
as Knuth reading words the six permutations of `0 1 2`. Two of them rectify to each of the two
standard tableaux of shape `(2, 1)`, one to the row and one to the column, and
`6 = 1 · 1 + 2 · 2 + 1 · 1`. The Littlewood--Richardson tableaux of this shape and content `(2, 1)`
have the reading words `0 0 1` and `0 1 0`. Their standardizations have the Knuth reading words
`2 0 1` and `0 2 1`, and these are the two standard tableaux of that shape rectifying to the tableau
with rows `0 1` and `2`.

No symmetric functions are used.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff`: the Littlewood--Richardson
  tableaux are the tableaux that rectify to a highest-weight tableau.
* `TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`,
  `TauCeti.SkewStandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`: the
  Littlewood--Richardson coefficient counts the semistandard, or standard, tableaux with a given
  rectification.
* `TauCeti.SkewStandardYoungTableau.natCard_robinsonSchensted_fst_eq_natCard_lrTableau`: the same
  count, with the rectification computed by Schensted insertion.
* `YoungDiagram.card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount`:
  the number of standard tableaux of a skew shape in terms of those of straight shapes.
* `TauCeti.SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord`: a tableau of
  content `ν` is a Littlewood--Richardson tableau exactly when its standardization rectifies to
  `P_ν`.
* `TauCeti.LRTableau.rowKnuthReadingWord_highestWeight`: row `i` of the highest-weight tableau
  reads `ν_i` letters `i`.
* `TauCeti.LRTableau.standardizeEquiv`: standardization as a bijection.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* M. A. A. van Leeuwen, *The Littlewood--Richardson rule, and related combinatorics*, in:
  Interaction of Combinatorics and Representation Theory, MSJ Memoirs 11 (2001), 95--145,
  Theorem 1.4.4 and Corollary 2.5.3.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Theorems A1.3.1 and A1.3.3, and Lemma A1.3.7, p. 434, whose proof
  contains the standardization of the highest-weight tableau.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The statements correspond to
  `EnumerativeCombinatorics.lrCoeff_eq_card_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean`, to
  `EnumerativeCombinatorics.lrCoeff_eq_card_insertWord_readingWord` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`, and to
  `EnumerativeCombinatorics.exists_isLRTableau_standardization_iff_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean`. There the
  target is standard and the Littlewood--Richardson tableaux are recognized by their
  standardizations; here the lattice condition is compared directly with that of the rectification,
  and the bijection with the standard tableaux rectifying to `P_ν` is proved separately.
  `TauCeti.LRTableau.standardize_highestWeight` corresponds to
  `EnumerativeCombinatorics.ofSkewSSYT_standardization_eq_rowFilling` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StraightLRTableau.lean`.
-/

public section

namespace TauCeti

open List

variable {inner outer ν : YoungDiagram}

namespace SkewSemistandardYoungTableau

/-- **The Littlewood--Richardson tableaux are the skew tableaux that rectify to a highest-weight
tableau**: a skew tableau rectifies to the highest-weight tableau of shape `ν` exactly when it has
content `ν` and its reading word is a lattice word. -/
theorem rectify_eq_highestWeight_iff {T : SkewSemistandardYoungTableau inner outer} :
    T.rectify = ⟨ν, (LRTableau.highestWeight ν).val⟩ ↔
      ⇑T.content = ν.rowLen ∧ T.readingWord.IsLatticeWord := by
  rw [← content_rectify, ← isLatticeWord_readingWord_rectify_iff]
  generalize T.rectify = U
  constructor
  · rintro rfl
    exact (LRTableau.highestWeight ν).property
  · intro h
    obtain ⟨κ, U⟩ := U
    obtain rfl : κ = ν := LRTableau.outer_eq_content ⟨U, h⟩
    exact congrArg (Sigma.mk κ) <| congrArg Subtype.val <|
      Subsingleton.elim (⟨U, h⟩ : LRTableau ⊥ κ κ) (LRTableau.highestWeight κ)

/-- **The rectification count**: for every semistandard tableau `U` of straight shape `ν`, the
Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the number of
semistandard tableaux of shape `outer / inner` with rectification `U`. -/
theorem natCard_rectify_eq_natCard_lrTableau (U : SkewSemistandardYoungTableau ⊥ ν) :
    Nat.card {T : SkewSemistandardYoungTableau inner outer // T.rectify = ⟨ν, U⟩} =
      Nat.card (LRTableau inner outer ν) :=
  (natCard_rectify_eq_natCard_rectify U (LRTableau.highestWeight ν).val).trans <|
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ => rectify_eq_highestWeight_iff

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- **The rectification count for standard tableaux**: for every standard Young tableau `U` of shape
`ν`, the Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the number of
standard tableaux of shape `outer / inner` with rectification `U`. -/
theorem natCard_rectify_eq_natCard_lrTableau (U : StandardYoungTableau ν) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
        T.toSemistandard.rectify = ⟨ν, ((botEquiv ν).symm U).toSemistandard⟩} =
      Nat.card (LRTableau inner outer ν) := by
  rw [← SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau
    ((botEquiv ν).symm U).toSemistandard]
  refine Nat.card_congr <| ((toSemistandardEquiv inner outer).subtypeEquiv fun T => by
    rw [coe_toSemistandardEquiv_apply]).trans (Equiv.subtypeSubtypeEquivSubtype fun {T} h => ?_)
  have hcard := T.card_rectify_fst
  rw [h] at hcard
  ext k
  rw [← content_rectify, h, content_toSemistandard, ← hcard]
  simp [YoungDiagram.card]

/-- **The rectification count in terms of Schensted insertion**: for every standard Young tableau
`U` of shape `ν`, the Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the
number of standard tableaux of shape `outer / inner` whose Knuth reading word has insertion tableau
`U`. -/
theorem natCard_robinsonSchensted_fst_eq_natCard_lrTableau (U : StandardYoungTableau ν) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
        (robinsonSchensted T.toSemistandard.knuthReadingWord).1 =
          U.toRows.map (List.map Fin.val)} =
      Nat.card (LRTableau inner outer ν) := by
  simp only [← rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq,
    natCard_rectify_eq_natCard_lrTableau]

end SkewStandardYoungTableau

/-! ### Highest-weight and row-superstandard tableaux -/

/-- **A Littlewood--Richardson tableau of content `ν` rectifies to the highest-weight tableau** of
shape `ν`. -/
@[simp]
theorem LRTableau.rectify_eq (T : LRTableau inner outer ν) :
    T.val.rectify = ⟨ν, (highestWeight ν).val⟩ :=
  SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff.mpr T.property

/-- **The highest-weight tableau standardizes to the row-superstandard tableau**, which numbers the
cells of `ν` row by row. -/
@[simp]
theorem LRTableau.standardize_highestWeight :
    (highestWeight ν).val.standardize =
      (SkewStandardYoungTableau.botEquiv ν).symm (StandardYoungTableau.rowSuperstandard ν) := by
  refine SkewSemistandardYoungTableau.standardize_eq_iff.mpr fun a b hab => ?_
  have ha := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp a.property).1
  have hb := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp b.property).1
  simp only [Fin.lt_def, SkewStandardYoungTableau.botEquiv_symm_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val] at hab
  simpa only [highestWeight_apply, ite_eq_left ha, ite_eq_left hb] using
    (YoungDiagram.readingIndex_lt_readingIndex_iff ha hb).mp hab

/-- **Row `i` of the highest-weight tableau of shape `ν` reads `ν_i` letters `i`.** -/
@[simp]
theorem LRTableau.rowKnuthReadingWord_highestWeight (i : ℕ) :
    (highestWeight ν).val.rowKnuthReadingWord i = replicate (ν.rowLen i) i := by
  refine eq_replicate_iff.mpr ⟨by simp, fun k hk => ?_⟩
  obtain ⟨j, -, hj, rfl⟩ := (SkewSemistandardYoungTableau.mem_rowKnuthReadingWord _).mp hk
  simp [hj]

/-! ### Destandardization along the rows of `ν` -/

/-- The row of the row-superstandard tableau of `ν` containing the label `m`: the least `k` with
`m < ν_0 + ⋯ + ν_k`, for `m < |ν|`. -/
private def labelRow (ν : YoungDiagram) (m : ℕ) : ℕ :=
  Nat.find (p := fun k => m < ∑ i ∈ Finset.range (k + 1), ν.rowLen i ∨ ν.colLen 0 ≤ k)
    ⟨_, .inr le_rfl⟩

private theorem monotone_labelRow : Monotone (labelRow ν) := fun _ _ h =>
  Nat.find_mono fun _ hk => hk.imp_left h.trans_lt

private theorem labelRow_lt_iff {m k : ℕ} (hm : m < ν.card) :
    labelRow ν m < k ↔ m < ∑ i ∈ Finset.range k, ν.rowLen i := by
  have hmono {a b : ℕ} (hab : a ≤ b) :
      ∑ i ∈ Finset.range a, ν.rowLen i ≤ ∑ i ∈ Finset.range b, ν.rowLen i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hab)
  rw [labelRow, Nat.find_lt_iff]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact h.trans_le (hmono hj)
    · rw [YoungDiagram.card_eq_sum_range_rowLen ν le_rfl] at hm
      exact hm.trans_le (hmono (h.trans hj.le))
  · intro h
    obtain _ | k := k
    · simp at h
    · exact ⟨k, k.lt_succ_self, .inl h⟩

/-- A label in one of the rows of `ν` is less than `|ν|`. -/
private theorem lt_card_of_labelRow_lt {m : ℕ} (h : labelRow ν m < ν.colLen 0) : m < ν.card := by
  rw [labelRow, Nat.find_lt_iff] at h
  obtain ⟨j, hj, h | h⟩ := h
  · rw [YoungDiagram.card_eq_sum_range_rowLen ν le_rfl]
    exact h.trans_le (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj))
  · omega

/-- A semistandard tableau of content `ν` is the destandardization of its standardization along
`labelRow ν`. -/
private theorem apply_eq_labelRow_standardize {L : SkewSemistandardYoungTableau inner outer}
    (hL : ⇑L.content = ν.rowLen) (c : ↥(outer.cells \ inner.cells)) :
    L c.val.1 c.val.2 = labelRow ν (L.standardize c) := by
  have hc : (L.standardize c : ℕ) < ν.card := by
    have := (L.standardize c).isLt
    have := L.card_eq_of_content_eq hL
    omega
  refine eq_of_forall_gt_iff fun k => ?_
  rw [labelRow_lt_iff hc, ← L.standardize_lt_sum_content_iff c k]
  simp only [hL]

private theorem knuthReadingWord_eq_map_labelRow {L : SkewSemistandardYoungTableau inner outer}
    (hL : ⇑L.content = ν.rowLen) :
    L.knuthReadingWord = L.standardize.toSemistandard.knuthReadingWord.map (labelRow ν) :=
  SkewSemistandardYoungTableau.knuthReadingWord_eq_map_of_forall fun i j h₁ h₂ => by
    have hc : (i, j) ∈ outer.cells \ inner.cells := by simpa using And.intro h₂ h₁
    exact (apply_eq_labelRow_standardize hL ⟨(i, j), hc⟩).trans
      (congrArg _ (SkewStandardYoungTableau.toSemistandard_apply _ ⟨(i, j), hc⟩).symm)

/-- In the Knuth reading word of the standardization of a tableau of content `ν`, the labels in one
row of the row-superstandard tableau of `ν` occur in increasing order. -/
private theorem pairwise_knuthReadingWord_standardize
    {L : SkewSemistandardYoungTableau inner outer} (hL : ⇑L.content = ν.rowLen) :
    L.standardize.toSemistandard.knuthReadingWord.Pairwise
      fun a b => labelRow ν a = labelRow ν b → a ≤ b := by
  have h : (L.standardize.toSemistandard.knuthReadingWord.map (labelRow ν)).stdWord =
      (L.standardize.toSemistandard.knuthReadingWord.map id).stdWord := by
    rw [map_id, SkewStandardYoungTableau.stdWord_knuthReadingWord_toSemistandard,
      ← knuthReadingWord_eq_map_labelRow hL,
      ← SkewSemistandardYoungTableau.knuthReadingWord_toSemistandard_standardize]
  exact (stdWord_map_eq_stdWord_map_iff.mp h).imp fun h he => h.mp he.le

/-- A weakly increasing row of distinct labels, all in row `i` of the row-superstandard tableau of
`ν` and as many as the cells of that row, is that row. -/
private theorem eq_range'_of_map_labelRow_eq {r : List ℕ} {i : ℕ} (hr : r.SortedLE) (hn : r.Nodup)
    (h : r.map (labelRow ν) = replicate (ν.rowLen i) i) :
    r = range' (∑ k ∈ Finset.range i, ν.rowLen k) (ν.rowLen i) := by
  have hlen : r.length = ν.rowLen i := by simpa using congrArg length h
  have hmem (x : ℕ) (hx : x ∈ r) : x ∈ range' (∑ k ∈ Finset.range i, ν.rowLen k) (ν.rowLen i) := by
    have hx' : labelRow ν x = i := eq_of_mem_replicate (h ▸ mem_map_of_mem hx)
    have hlt : x < ν.card := lt_card_of_labelRow_lt
      (hx' ▸ YoungDiagram.rowLen_pos_iff.mp (hlen ▸ length_pos_of_mem hx))
    have h₁ := labelRow_lt_iff (k := i) hlt
    have h₂ := labelRow_lt_iff (k := i + 1) hlt
    rw [hx'] at h₁ h₂
    rw [Finset.sum_range_succ] at h₂
    rw [mem_range'_1]
    omega
  refine ((hn.subperm hmem).perm_of_length_le (by simp [hlen])).eq_of_sortedLE hr ?_
  exact sortedLE_iff_pairwise.mpr ((pairwise_lt_range' 1).imp le_of_lt)

/-- A word of distinct labels whose insertion tableau becomes the highest-weight tableau of shape
`ν` on replacing each label by its row in the row-superstandard tableau has the rows of the
row-superstandard tableau as insertion tableau. -/
private theorem robinsonSchensted_fst_eq_of_map {s : List ℕ} (hs : s.Nodup)
    (h : (robinsonSchensted s).1.map (map (labelRow ν)) =
      (range (ν.colLen 0)).map fun i => replicate (ν.rowLen i) i) :
    (robinsonSchensted s).1 =
      (range (ν.colLen 0)).map fun i => range' (∑ k ∈ Finset.range i, ν.rowLen k) (ν.rowLen i) := by
  have hnodup := (flatten_robinsonSchensted_fst_perm s).nodup_iff.mpr hs
  refine ext_getElem (by simpa using congrArg length h) fun i h₁ h₂ => ?_
  have hrow := congrArg (·[i]?) h
  simp only [getElem?_map, getElem?_eq_getElem h₁, Option.map_some,
    getElem?_range (show i < ν.colLen 0 by simpa using h₂)] at hrow
  rw [getElem_map, getElem_range]
  exact eq_range'_of_map_labelRow_eq ((isTableauRows_robinsonSchensted_fst s).sortedLE _
      (getElem_mem h₁)) ((nodup_flatten.mp hnodup).1 _ (getElem_mem h₁))
    (Option.some_injective _ hrow)

/-! ### Standardization of Littlewood--Richardson tableaux -/

namespace SkewSemistandardYoungTableau

/-- **A tableau of content `ν` is a Littlewood--Richardson tableau exactly when its standardization
rectifies to the row-superstandard tableau** of shape `ν`, which numbers the cells of `ν` row by
row. -/
theorem rectify_standardize_eq_iff_isLatticeWord {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = ν.rowLen) :
    T.standardize.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩ ↔
      T.readingWord.IsLatticeWord := by
  set HW := (LRTableau.highestWeight ν).val
  have hHW : ⇑HW.content = ν.rowLen := (LRTableau.highestWeight ν).property.1
  rw [← and_iff_right (b := T.readingWord.IsLatticeWord) hT, ← rectify_eq_highestWeight_iff,
    ← LRTableau.standardize_highestWeight,
    ← jdtEquiv_bot_iff_rectify_eq, ← jdtEquiv_bot_iff_rectify_eq, jdtEquiv_iff_knuthEquiv,
    jdtEquiv_iff_knuthEquiv]
  dsimp only
  rw [knuthReadingWord_eq_map_labelRow hT, knuthReadingWord_eq_map_labelRow hHW]
  have hs := pairwise_knuthReadingWord_standardize hT
  have ht := pairwise_knuthReadingWord_standardize hHW
  refine ⟨fun h => h.map_of_pairwise monotone_labelRow ht, fun h => ?_⟩
  -- Both standardizations insert to the rows of the row-superstandard tableau.
  have hps := T.standardize.nodup_knuthReadingWord_toSemistandard
  have hpt := HW.standardize.nodup_knuthReadingWord_toSemistandard
  have key : (robinsonSchensted (HW.standardize.toSemistandard.knuthReadingWord.map
      (labelRow ν))).1 = (range (ν.colLen 0)).map fun i => replicate (ν.rowLen i) i := by
    rw [← knuthReadingWord_eq_map_labelRow hHW, robinsonSchensted_knuthReadingWord_fst]
    exact map_congr_left fun i _ => LRTableau.rowKnuthReadingWord_highestWeight i
  have hmap {x : List ℕ} (hx : x.Pairwise fun a b => labelRow ν a = labelRow ν b → a ≤ b) :
      (robinsonSchensted x).1.map (List.map (labelRow ν)) =
        (robinsonSchensted (x.map (labelRow ν))).1 := by
    rw [robinsonSchensted_map monotone_labelRow hx]
  rw [knuthEquiv_iff_robinsonSchensted_fst_eq] at h ⊢
  rw [robinsonSchensted_fst_eq_of_map hps (by rw [hmap hs, h, key]),
    robinsonSchensted_fst_eq_of_map hpt (by rw [hmap ht, key])]

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

/-- **A standard skew tableau rectifying to the row-superstandard tableau of shape `ν` is the
standardization of a Littlewood--Richardson tableau of content `ν`.** -/
theorem exists_lrTableau_standardize_eq (T : SkewStandardYoungTableau inner outer)
    (h : T.toSemistandard.rectify = ⟨ν, ((botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩) :
    ∃ L : LRTableau inner outer ν, L.val.standardize = T := by
  have hHW := (LRTableau.highestWeight ν).property.1
  have hk := h
  rw [← LRTableau.standardize_highestWeight,
    ← SkewSemistandardYoungTableau.jdtEquiv_bot_iff_rectify_eq,
    SkewSemistandardYoungTableau.jdtEquiv_iff_knuthEquiv] at hk
  have hs := (hk.pairwise_iff monotone_labelRow).mpr (pairwise_knuthReadingWord_standardize hHW)
  -- Labels in one row of the row-superstandard tableau increase from left to right in `T`.
  have hT (a b : ↥(outer.cells \ inner.cells)) (hab : T a < T b)
      (he : labelRow ν (T a) = labelRow ν (T b)) : a.val.2 < b.val.2 := by
    by_contra hle
    rw [not_lt] at hle
    rcases le_or_gt b.val.1 a.val.1 with h₁ | h₁
    · exact (T.strictMono.monotone (show b ≤ a from Prod.mk_le_mk.mpr ⟨h₁, hle⟩)).not_gt hab
    · have := SkewSemistandardYoungTableau.rel_of_pairwise_knuthReadingWord hs b.property
        a.property h₁
      rw [toSemistandard_apply, toSemistandard_apply] at this
      exact (this he.symm).not_gt hab
  let L := T.destandardize (labelRow ν) monotone_labelRow hT
  have hL : ⇑L.content = ν.rowLen := funext fun k => by
    rw [← SkewSemistandardYoungTableau.count_knuthReadingWord, knuthReadingWord_destandardize,
      (hk.perm.map _).count_eq, ← knuthReadingWord_eq_map_labelRow hHW,
      SkewSemistandardYoungTableau.count_knuthReadingWord, hHW]
  refine ⟨⟨L, hL, (SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord hL).mp ?_⟩,
    standardize_destandardize⟩
  rwa [standardize_destandardize]

end SkewStandardYoungTableau

namespace LRTableau

/-- **The standardization of a Littlewood--Richardson tableau of content `ν` rectifies to the
row-superstandard tableau** of shape `ν`. -/
theorem rectify_standardize (L : LRTableau inner outer ν) :
    L.val.standardize.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩ :=
  (SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord L.property.1).mpr
    L.property.2

/-- **Standardization of Littlewood--Richardson tableaux**: standardization is a bijection from the
Littlewood--Richardson tableaux of shape `outer / inner` and content `ν` onto the standard tableaux
of shape `outer / inner` that rectify to the row-superstandard tableau of shape `ν`. -/
noncomputable def standardizeEquiv (inner outer ν : YoungDiagram) :
    LRTableau inner outer ν ≃ {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩} :=
  Equiv.ofBijective
    (fun L => ⟨L.val.standardize, L.rectify_standardize⟩)
    ⟨fun L L' h => Subtype.ext <| SkewSemistandardYoungTableau.eq_of_standardize_eq_of_content_eq
        (congrArg Subtype.val h) (DFunLike.coe_injective (L.property.1.trans L'.property.1.symm)),
      fun T => (T.val.exists_lrTableau_standardize_eq T.property).imp fun _ h => Subtype.ext h⟩

/-- The bijection `TauCeti.LRTableau.standardizeEquiv` is standardization. -/
@[simp]
theorem coe_standardizeEquiv_apply (L : LRTableau inner outer ν) :
    (standardizeEquiv inner outer ν L : SkewStandardYoungTableau inner outer) =
      L.val.standardize :=
  (rfl)

/-- The Littlewood--Richardson tableau that `TauCeti.LRTableau.standardizeEquiv` recovers from a
standard tableau `T` has standardization `T`. -/
@[simp]
theorem standardize_standardizeEquiv_symm (T : {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩}) :
    ((standardizeEquiv inner outer ν).symm T).val.standardize = T.val := by
  rw [← coe_standardizeEquiv_apply, Equiv.apply_symm_apply]

end LRTableau

end TauCeti

namespace YoungDiagram

open TauCeti SkewStandardYoungTableau

/-- **Counting standard skew tableaux by the shape of their rectifications**:
`f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`, where `ν` runs over the partitions of `|λ| - |μ|`. Both sides vanish
unless `μ ≤ λ`. -/
theorem card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount
    (inner outer : YoungDiagram) :
    Fintype.card (SkewStandardYoungTableau inner outer) =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (LRTableau inner outer (.ofPartition ν)) * standardCount (.ofPartition ν) := by
  -- Every standard skew tableau has exactly one rectification, and that is a standard tableau.
  let R : (Σ ν : (outer.card - inner.card).Partition, StandardYoungTableau (.ofPartition ν)) →
      Σ κ, SkewSemistandardYoungTableau ⊥ κ :=
    Sigma.map ofPartition fun _ U => ((botEquiv _).symm U).toSemistandard
  have hR : Function.Injective R := ofPartition_injective.sigma_map fun _ =>
    toSemistandard_injective.comp (botEquiv _).symm.injective
  have hex (T : SkewStandardYoungTableau inner outer) : ∃ U, R U = T.toSemistandard.rectify := by
    obtain ⟨U, hU⟩ := T.exists_rectify_toSemistandard_eq
    have hcard := T.toSemistandard.card_rectify_fst
    generalize T.toSemistandard.rectify = V at U hU hcard
    obtain ⟨κ, V⟩ := V
    obtain ⟨ν, rfl⟩ : ∃ ν : (outer.card - inner.card).Partition, .ofPartition ν = κ :=
      ⟨_, ofPartition_toPartition hcard⟩
    exact ⟨⟨ν, U⟩, hU.symm⟩
  choose r hr using hex
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h (U : StandardYoungTableau (.ofPartition ν)) :
      Nat.card {T : SkewStandardYoungTableau inner outer // r T = ⟨ν, U⟩} =
        Nat.card (LRTableau inner outer (.ofPartition ν)) := by
    rw [← natCard_rectify_eq_natCard_lrTableau U]
    exact Nat.card_congr <| Equiv.subtypeEquivRight fun T => by
      rw [← hR.eq_iff, hr]
      simp only [R, Sigma.map]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, standardCount_def, mul_comm]

end YoungDiagram
