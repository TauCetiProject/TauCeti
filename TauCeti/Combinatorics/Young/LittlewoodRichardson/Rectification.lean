/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord

/-!
# Littlewood–Richardson tableaux, rectification and standardization

A semistandard skew tableau of content `ν` is a Littlewood–Richardson tableau exactly when it
rectifies to the highest-weight tableau of shape `ν`, whose row `i` consists of `i`s
(`TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff_rectify_eq`). Indeed the
Littlewood–Richardson reading word is the reverse of the Knuth reading word, Knuth equivalence
preserves the lattice property of the reversed word (`List.KnuthEquiv.isLatticeWord_reverse_iff`),
and a tableau of straight shape whose reading word is a lattice word is the highest-weight tableau.

The standardization of the highest-weight tableau of shape `ν` is the row-superstandard tableau
`P_ν`, which numbers the cells of `ν` row by row
(`TauCeti.LRTableau.standardize_highestWeight`). Standardization is a bijection from the
Littlewood–Richardson tableaux of shape `λ / μ` and content `ν` onto the standard tableaux of shape
`λ / μ` that rectify to `P_ν` (`TauCeti.LRTableau.standardizeEquiv`). A standard tableau `T`
rectifying to `P_ν` is recovered from the tableau `L` obtained by replacing each label of `T` by its
row in `P_ν`: restricted to the labels of one row of `P_ν`, the Knuth reading word of `T` is Knuth
equivalent to an increasing word, hence increasing, so these labels increase from left to right in
`T` and `L` is semistandard with standardization `T`. Conversely, standardization relabels the
insertion tableau of a reading word compatibly with this replacement. Consequently the standard
tableaux of shape `λ / μ` rectifying to `P_ν` number the Littlewood–Richardson coefficient
`c^λ_(μν)` (`TauCeti.natCard_rectify_eq_rowSuperstandard`).

For example, the Littlewood–Richardson tableaux of shape `(3, 2, 1) / (2, 1)` and content `(2, 1)`
have the reading words `0 0 1` and `0 1 0`. Their standardizations have the Knuth reading words
`2 0 1` and `0 2 1`, and these are the two standard tableaux of that shape rectifying to the tableau
with rows `0 1` and `2`.

## Main results

* `List.KnuthEquiv.isLatticeWord_reverse_iff`: Knuth equivalence preserves the lattice property of
  the reversed word.
* `TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff_rectify_eq`: a tableau of
  content `ν` is a Littlewood–Richardson tableau exactly when it rectifies to the highest-weight
  tableau.
* `TauCeti.SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord`: the same, with
  the standardization rectifying to `P_ν`.
* `TauCeti.LRTableau.standardizeEquiv`: standardization as a bijection.
* `TauCeti.natCard_rectify_eq_rowSuperstandard`: the number of standard skew tableaux rectifying to
  `P_ν` is a Littlewood–Richardson coefficient.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 5.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Section A1.3.
* M. A. A. van Leeuwen, *The Littlewood–Richardson rule, and related combinatorics*, in
  *Interaction of combinatorics and representation theory*, MSJ Memoirs 11 (2001), Section 1.4.
-/

public section

namespace List

/-- Appending a letter in front of a word whose reverse is a lattice word. -/
private theorem isLatticeWord_reverse_cons {x : ℕ} {s : List ℕ} :
    (x :: s).reverse.IsLatticeWord ↔
      s.reverse.IsLatticeWord ∧ ∀ i, x = i + 1 → s.count (i + 1) < s.count i := by
  simp only [reverse_cons, isLatticeWord_append_singleton, count_reverse]

/-- Whether the reverse of `a ++ w` is a lattice word depends only on whether the reverse of `w`
is one and on the letters of `w`. -/
private theorem isLatticeWord_reverse_append_congr (a : List ℕ) {w w' : List ℕ} (hp : w.Perm w')
    (h : w.reverse.IsLatticeWord ↔ w'.reverse.IsLatticeWord) :
    (a ++ w).reverse.IsLatticeWord ↔ (a ++ w').reverse.IsLatticeWord := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    simp only [cons_append, isLatticeWord_reverse_cons, ih, (hp.append_left a).count_eq]

/-- **Knuth relations preserve the lattice property of the reversed word.** -/
theorem KnuthMove.isLatticeWord_reverse_iff {u v : List ℕ} (h : KnuthMove u v) :
    u.reverse.IsLatticeWord ↔ v.reverse.IsLatticeWord := by
  cases h with
  | @xzy a b x y z hxy hyz =>
    simp only [append_assoc, cons_append, nil_append]
    refine isLatticeWord_reverse_append_congr a (.swap _ _ _) ?_
    simp only [isLatticeWord_reverse_cons, count_cons, beq_iff_eq]
    constructor <;> rintro ⟨⟨⟨hb, h₁⟩, h₂⟩, h₃⟩ <;>
      refine ⟨⟨⟨hb, h₁⟩, fun i hi => ?_⟩, fun i hi => ?_⟩ <;>
      have := hb.count_succ_le i <;> simp only [count_reverse] at this <;>
      have := h₁ i <;> have := h₂ i <;> have := h₃ i <;> split_ifs at * <;> omega
  | @yxz a b x y z hxy hyz =>
    simp only [append_assoc, cons_append, nil_append]
    refine isLatticeWord_reverse_append_congr a ((Perm.swap _ _ _).cons _) ?_
    simp only [isLatticeWord_reverse_cons, count_cons, beq_iff_eq]
    constructor <;> rintro ⟨⟨⟨hb, h₁⟩, h₂⟩, h₃⟩ <;>
      refine ⟨⟨⟨hb, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩ <;>
      have := h₁ i <;> have := h₂ i <;> have := h₃ i <;> split_ifs at * <;> omega

/-- **Knuth equivalence preserves the lattice property of the reversed word**: the reverse of one
of two Knuth equivalent words is a lattice word exactly when the reverse of the other is. -/
theorem KnuthEquiv.isLatticeWord_reverse_iff {u v : List ℕ} (h : KnuthEquiv u v) :
    u.reverse.IsLatticeWord ↔ v.reverse.IsLatticeWord := by
  rw [knuthEquiv_iff_eqvGen] at h
  induction h with
  | rel _ _ h => exact KnuthMove.isLatticeWord_reverse_iff h
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end List

namespace TauCeti

open List

variable {inner outer ν : YoungDiagram}

namespace SkewSemistandardYoungTableau

/-- **A skew tableau is a Littlewood–Richardson tableau exactly when it rectifies to the
highest-weight tableau**: for a semistandard tableau of content `ν`, the reading word is a lattice
word exactly when the rectification is the tableau of shape `ν` whose row `i` consists of `i`s. -/
theorem isLatticeWord_readingWord_iff_rectify_eq {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = ν.rowLen) :
    T.readingWord.IsLatticeWord ↔ T.rectify = ⟨ν, (LRTableau.highestWeight ν).val⟩ := by
  rw [← reverse_knuthReadingWord, ← T.knuthEquiv_knuthReadingWord_rectify.isLatticeWord_reverse_iff,
    reverse_knuthReadingWord]
  have hc : ⇑T.rectify.2.content = ν.rowLen := by rw [content_rectify, hT]
  generalize T.rectify = R at hc ⊢
  obtain ⟨μ, R⟩ := R
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- The rectification is a Littlewood–Richardson tableau of straight shape.
    obtain rfl := LRTableau.outer_eq_content ⟨R, hc, h⟩
    exact congrArg (Sigma.mk μ) (congrArg Subtype.val
      (Subsingleton.elim (⟨R, hc, h⟩ : LRTableau ⊥ μ μ) (LRTableau.highestWeight μ)))
  · cases h
    exact (LRTableau.highestWeight ν).property.2

end SkewSemistandardYoungTableau

/-- **A Littlewood–Richardson tableau of content `ν` rectifies to the highest-weight tableau** of
shape `ν`. -/
theorem LRTableau.rectify_eq (T : LRTableau inner outer ν) :
    T.val.rectify = ⟨ν, (highestWeight ν).val⟩ :=
  (SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff_rectify_eq T.property.1).mp
    T.property.2

/-- **The highest-weight tableau standardizes to the row-superstandard tableau**, which numbers the
cells of `ν` row by row. -/
theorem LRTableau.standardize_highestWeight :
    (highestWeight ν).val.standardize =
      (SkewStandardYoungTableau.botEquiv ν).symm (StandardYoungTableau.rowSuperstandard ν) := by
  refine SkewSemistandardYoungTableau.standardize_eq_iff.mpr fun a b hab => ?_
  have ha := (Finset.mem_sdiff.mp a.property).1
  have hb := (Finset.mem_sdiff.mp b.property).1
  rw [YoungDiagram.mem_cells] at ha hb
  rw [Fin.lt_def, SkewStandardYoungTableau.botEquiv_symm_apply_val,
    SkewStandardYoungTableau.botEquiv_symm_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val] at hab
  simp only [highestWeight_apply, ha, hb, ↓reduceIte]
  rcases lt_trichotomy a.val.1 b.val.1 with h | h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    simp only [YoungDiagram.readingIndex_def, h] at hab
    omega
  · exact absurd hab (YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt hb h).not_gt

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

/-- Row `i` of the highest-weight tableau of shape `ν` reads `ν_i` letters `i`. -/
private theorem rowKnuthReadingWord_highestWeight (i : ℕ) :
    (LRTableau.highestWeight ν).val.rowKnuthReadingWord i = replicate (ν.rowLen i) i := by
  refine eq_replicate_iff.mpr ⟨by simp, fun k hk => ?_⟩
  obtain ⟨j, -, hj, rfl⟩ := (SkewSemistandardYoungTableau.mem_rowKnuthReadingWord _).mp hk
  simp [hj]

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

/-! ### Standardization of Littlewood–Richardson tableaux -/

namespace SkewSemistandardYoungTableau

/-- **A tableau of content `ν` is a Littlewood–Richardson tableau exactly when its standardization
rectifies to the row-superstandard tableau** of shape `ν`, which numbers the cells of `ν` row by
row. -/
theorem rectify_standardize_eq_iff_isLatticeWord {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = ν.rowLen) :
    T.standardize.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩ ↔
      T.readingWord.IsLatticeWord := by
  set HW := (LRTableau.highestWeight ν).val
  have hHW : ⇑HW.content = ν.rowLen := (LRTableau.highestWeight ν).property.1
  rw [isLatticeWord_readingWord_iff_rectify_eq hT, ← LRTableau.standardize_highestWeight,
    ← jdtEquiv_bot_iff_rectify_eq, ← jdtEquiv_bot_iff_rectify_eq, jdtEquiv_iff_knuthEquiv,
    jdtEquiv_iff_knuthEquiv]
  dsimp only
  rw [knuthReadingWord_eq_map_labelRow hT, knuthReadingWord_eq_map_labelRow hHW]
  have hs := pairwise_knuthReadingWord_standardize hT
  have ht := pairwise_knuthReadingWord_standardize hHW
  refine ⟨fun h => h.map_of_pairwise monotone_labelRow ht, fun h => ?_⟩
  -- Both standardizations insert to the rows of the row-superstandard tableau.
  have hps := T.standardize.knuthReadingWord_toSemistandard_perm_range.nodup_iff.mpr nodup_range
  have hpt := HW.standardize.knuthReadingWord_toSemistandard_perm_range.nodup_iff.mpr nodup_range
  have key : (robinsonSchensted (HW.standardize.toSemistandard.knuthReadingWord.map
      (labelRow ν))).1 = (range (ν.colLen 0)).map fun i => replicate (ν.rowLen i) i := by
    rw [← knuthReadingWord_eq_map_labelRow hHW, robinsonSchensted_knuthReadingWord_fst]
    exact map_congr_left fun i _ => rowKnuthReadingWord_highestWeight i
  have hmap {x : List ℕ} (hx : x.Pairwise fun a b => labelRow ν a = labelRow ν b → a ≤ b) :
      (robinsonSchensted x).1.map (map (labelRow ν)) =
        (robinsonSchensted (x.map (labelRow ν))).1 := by
    rw [robinsonSchensted_map monotone_labelRow hx]
  rw [knuthEquiv_iff_robinsonSchensted_fst_eq] at h ⊢
  rw [robinsonSchensted_fst_eq_of_map hps (by rw [hmap hs, h, key]),
    robinsonSchensted_fst_eq_of_map hpt (by rw [hmap ht, key])]

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

/-- **A standard skew tableau rectifying to the row-superstandard tableau of shape `ν` is the
standardization of a Littlewood–Richardson tableau of content `ν`.** -/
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

/-- **Standardization of Littlewood–Richardson tableaux**: standardization is a bijection from the
Littlewood–Richardson tableaux of shape `outer / inner` and content `ν` onto the standard tableaux
of shape `outer / inner` that rectify to the row-superstandard tableau of shape `ν`. -/
noncomputable def standardizeEquiv (inner outer ν : YoungDiagram) :
    LRTableau inner outer ν ≃ {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩} :=
  Equiv.ofBijective
    (fun L => ⟨L.val.standardize,
      (SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord L.property.1).mpr
        L.property.2⟩)
    ⟨fun L L' h => Subtype.ext <| SkewSemistandardYoungTableau.eq_of_standardize_eq_of_content_eq
        (congrArg Subtype.val h) (DFunLike.coe_injective (L.property.1.trans L'.property.1.symm)),
      fun T => (T.val.exists_lrTableau_standardize_eq T.property).imp fun _ h => Subtype.ext h⟩

/-- The bijection `TauCeti.LRTableau.standardizeEquiv` is standardization. -/
@[simp]
theorem coe_standardizeEquiv_apply (L : LRTableau inner outer ν) :
    (standardizeEquiv inner outer ν L : SkewStandardYoungTableau inner outer) =
      L.val.standardize :=
  (rfl)

end LRTableau

/-- **The rectification count for the row-superstandard tableau**: the standard tableaux of shape
`outer / inner` that rectify to the row-superstandard tableau of shape `ν` number the
Littlewood–Richardson coefficient `c^outer_(inner ν)`. -/
theorem natCard_rectify_eq_rowSuperstandard (inner outer ν : YoungDiagram) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩} =
      Nat.card (LRTableau inner outer ν) :=
  Nat.card_congr (LRTableau.standardizeEquiv inner outer ν).symm

end TauCeti
