/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Combinatorics.Young.Schensted.WordShape

import TauCeti.Combinatorics.Young.Schensted.Bumping
import TauCeti.Data.Fin.Tuple.Standardize

/-!
# The triangle of shapes of a word

For a word `w` of natural numbers, `w.shapeTriangle k j` is the shape of the insertion tableau of
the letters of `w` in the interval `[k, j)`. These diagrams form a triangle, with empty diagrams on
the diagonal `k = j`. The triangle depends only on the insertion tableau `P(w)`: the diagrams with
`k = 0` are the shapes of the parts of `P(w)` with entries less than `j`, and they determine the
whole triangle (`List.knuthEquiv_iff_forall_shapeTriangle_zero_left_eq`,
`List.KnuthEquiv.shapeTriangle_eq`).

The main result is the **local rule**, `List.covBy_and_covBy_shapeTriangle_iff`. If `k < j` occur
once each in `w`, then the diagrams strictly between `w.shapeTriangle (k + 1) j` and
`w.shapeTriangle k (j + 1)` in Young's lattice are exactly `w.shapeTriangle k j` and
`w.shapeTriangle (k + 1) (j + 1)`, which may coincide. The rule does not change when the two middle
diagrams are exchanged. It is the local rule of the growth diagrams of jeu de taquin, and its
symmetry is behind the description of Schützenberger's evacuation as a reflection of the triangle.

The rule holds for words over any linear order. Deleting the largest letter of a word, if it occurs
once, removes one cell from its shape (`List.wordShape_filter_lt_covBy`), and so does deleting the
smallest letter (`List.wordShape_filter_gt_covBy`). The two deletions are compared in
`List.covBy_and_covBy_wordShape_filter_iff`.

## Implementation notes

The tableaux are compared without slides. Deleting the smallest letter `a` from a word amounts, in
its insertion tableau, to inserting the rest of the first row into the lower rows. By the row
bumping lemma the largest letter `b` leaves its row at most once in the course of these insertions
(`TauCeti.exists_foldl_rowInsert_appendToRow`). So `b` ends in the row of the original tableau in
which it was, or one row higher and then in the same column.

## Main definitions

* `List.shapeTriangle`: the shapes of the insertion tableaux of the letters in an interval.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999), Appendix 1
  by S. Fomin, Proposition A1.2.7 (the local rule) and pp. 425--428 (the triangle and evacuation).
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.1 (the row bumping
  lemma).
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant.
  `List.covBy_and_covBy_shapeTriangle_iff` corresponds to
  `EnumerativeCombinatorics.jdtGrowth_localRule` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/GrowthLocalRule.lean`. That theorem is about
  the slides of a standard skew tableau and follows the paths of the slides; here the rule is about
  words, and the proof follows the insertion of the letters.
-/

public section

open List TauCeti

namespace TauCeti

variable {α : Type*} [LinearOrder α]

/-! ### Deleting the smallest letter of a word -/

/-- If `a` is a lower bound for the letters of a word, then deleting all letters `a` from the word
amounts, in its insertion tableau, to inserting the entries larger than `a` of the first row into
the lower rows. -/
private theorem robinsonSchensted_filter_gt_fst {w : List α} {a : α} (ha : ∀ x ∈ w, a ≤ x) :
    (robinsonSchensted (w.filter (a < ·))).1 =
      (((robinsonSchensted w).1.headD []).filter (a < ·)).foldl (fun T y => rowInsert y T)
        (robinsonSchensted w).1.tail := by
  have hIoi : {x | decide (a < x) = true}.OrdConnected := by
    simpa only [decide_eq_true_eq, Set.Ioi_def] using Set.ordConnected_Ioi
  rw [((knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).filter hIoi).robinsonSchensted_fst_eq]
  have hflat (z) (hz : z ∈ (robinsonSchensted w).1.flatten) : a ≤ z :=
    ha z ((flatten_robinsonSchensted_fst_perm w).subset hz)
  have hT := isTableauRows_robinsonSchensted_fst w
  generalize (robinsonSchensted w).1 = T at *
  obtain _ | ⟨_ | ⟨c, row⟩, rows⟩ := T
  · simp
  · exact absurd mem_cons_self hT.nil_notMem
  have hrows (z) (hz : z ∈ rows.rowsKnuthReadingWord) : a < z :=
    (hflat c (by simp)).trans_lt (hT.lt_of_mem_flatten (by simpa using hz))
  rw [rowsKnuthReadingWord_cons, filter_append,
    filter_eq_self.mpr fun z hz => decide_eq_true (hrows z hz), robinsonSchensted_append_fst,
    hT.tail.robinsonSchensted_rowsKnuthReadingWord, headD_cons, tail_cons]

/-- Let `a` be a lower bound for the letters of a word, and `b > a` its largest letter, occurring
once. The cell of `b` in the insertion tableau lies in some row `s`, and after the deletion of all
letters `a` in some row `t`. Either `t = s`, or `s = t + 1` and the two cells lie in the same
column. -/
private theorem exists_robinsonSchensted_fst_eq_appendToRow {w : List α} {a b : α} (hab : a < b)
    (hw : ∀ x ∈ w, a ≤ x ∧ x ≤ b) (hb : w.count b = 1) :
    ∃ s ≤ (robinsonSchensted (w.filter (· < b))).1.length,
      ∃ t ≤ (robinsonSchensted (w.filter fun x => a < x ∧ x < b)).1.length,
        (robinsonSchensted w).1 = appendToRow b s (robinsonSchensted (w.filter (· < b))).1 ∧
        (robinsonSchensted (w.filter (a < ·))).1 =
          appendToRow b t (robinsonSchensted (w.filter fun x => a < x ∧ x < b)).1 ∧
        (t = s ∨ s = t + 1 ∧
          ((robinsonSchensted (w.filter fun x => a < x ∧ x < b)).1.getD t []).length =
            ((robinsonSchensted (w.filter (· < b))).1.getD s []).length) := by
  obtain ⟨s, hs, heq⟩ := exists_robinsonSchensted_filter_le_fst_eq_appendToRow hb
  rw [filter_eq_self.mpr fun x hx => decide_eq_true (hw x hx).2] at heq
  have hflat (z) (hz : z ∈ (robinsonSchensted (w.filter (· < b))).1.flatten) : z < b :=
    lt_of_mem_flatten_robinsonSchensted_filter_lt hz
  have hle (z) (hz : z ∈ (robinsonSchensted (w.filter fun x => a < x ∧ x < b)).1.headD []) :
      z ≤ b :=
    le_of_mem_headD_robinsonSchensted_filter_lt (w := w.filter (a < ·))
      (by simpa only [filter_filter, ← Bool.decide_and, and_comm] using hz)
  have hT := isTableauRows_robinsonSchensted_fst (w.filter (· < b))
  have hU := robinsonSchensted_filter_gt_fst fun x hx => (hw x hx).1
  have hV := robinsonSchensted_filter_gt_fst (w := w.filter (· < b)) (a := a) fun x hx =>
    (hw x (mem_of_mem_filter hx)).1
  simp only [filter_filter, ← Bool.decide_and] at hV
  rw [heq] at hU
  generalize (robinsonSchensted (w.filter (· < b))).1 = T at *
  generalize (robinsonSchensted (w.filter fun x => a < x ∧ x < b)).1 = U at *
  cases s with
  | zero =>
    have hzero : appendToRow b 0 T = (T.headD [] ++ [b]) :: T.tail := by cases T <;> simp
    have hinsert : (robinsonSchensted (w.filter (a < ·))).1 = rowInsert b U := by
      simpa [hzero, hab, hV] using hU
    exact ⟨0, hs, 0, Nat.zero_le _, heq, hinsert.trans (rowInsert_of_forall_le hle), .inl rfl⟩
  | succ s =>
    obtain _ | ⟨row, rows⟩ := T
    · simp at hs
    rw [appendToRow_succ_cons, headD_cons, tail_cons] at hU
    rw [headD_cons, tail_cons] at hV
    obtain ⟨t, ht, heq', hts⟩ := exists_foldl_rowInsert_appendToRow (s := s) (b := b)
      hT.tail.sortedLE (by simpa using hs)
      ((hT.sortedLE _ mem_cons_self).pairwise.filter (a < ·)).sortedLE
      (fun y hy => hflat y (mem_flatten_of_mem mem_cons_self (mem_of_mem_filter hy)))
      fun z hz => hflat z (mem_append_right _ hz)
    rw [← hV] at ht heq' hts
    exact ⟨s + 1, hs, t, ht, heq, hU.trans heq', by grind⟩

/-- Let `a` be a lower bound for the letters of a word, and `b > a` its largest letter, occurring
once. The letter `b` adds a cell in some row `s` to the shape of the other letters, and after the
deletion of all letters `a` it adds a cell in some row `t`. Either `t = s`, or `s = t + 1` and the
two cells lie in the same column. -/
private theorem exists_rowLen_wordShape_eq {w : List α} {a b : α} (hab : a < b)
    (hw : ∀ x ∈ w, a ≤ x ∧ x ≤ b) (hb : w.count b = 1) :
    ∃ s t, (∀ i, w.wordShape.rowLen i =
          (w.filter (· < b)).wordShape.rowLen i + if i = s then 1 else 0) ∧
      (∀ i, (w.filter (a < ·)).wordShape.rowLen i =
          (w.filter fun x => a < x ∧ x < b).wordShape.rowLen i + if i = t then 1 else 0) ∧
      (t = s ∨ s = t + 1 ∧ (w.filter fun x => a < x ∧ x < b).wordShape.rowLen t =
        (w.filter (· < b)).wordShape.rowLen s) := by
  obtain ⟨s, hs, t, ht, heq, heq', hst⟩ := exists_robinsonSchensted_fst_eq_appendToRow hab hw hb
  simp only [rowLen_wordShape, heq, heq']
  exact ⟨s, t, length_getD_appendToRow b hs, length_getD_appendToRow b ht, hst⟩

end TauCeti

namespace List

variable {α : Type*} [LinearOrder α]

/-! ### Deleting an extreme letter from a word -/

/-- **Deleting the largest letter removes one cell**: if `k` occurs once in a word, the shape of the
letters at most `k` covers the shape of the letters less than `k` in Young's lattice. -/
theorem wordShape_filter_lt_covBy {w : List α} {k : α} (hk : w.count k = 1) :
    (w.filter (· < k)).wordShape ⋖ (w.filter (· ≤ k)).wordShape := by
  obtain ⟨s, hs, heq⟩ := exists_robinsonSchensted_filter_le_fst_eq_appendToRow hk
  obtain ⟨hc, h⟩ := YoungDiagram.isAddable_and_eq_addCell_iff (r := s)
    (μ := (w.filter (· < k)).wordShape)
    (ν := (w.filter (· ≤ k)).wordShape) |>.mpr fun i => by
      rw [rowLen_wordShape, rowLen_wordShape, heq, length_getD_appendToRow k hs]
  exact h ▸ hc.covBy_addCell

/-- Deleting the smallest letter of a word without repeated letters removes one cell from its
shape. -/
private theorem Nodup.wordShape_filter_gt_covBy {w : List α} (hw : w.Nodup) {a : α} (ha : a ∈ w)
    (hmin : ∀ x ∈ w, a ≤ x) : (w.filter (a < ·)).wordShape ⋖ w.wordShape := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨b, hb, hmax⟩ := w.toFinset.exists_max_image id ⟨a, by simpa using ha⟩
    simp only [mem_toFinset, id_eq] at hb hmax
    have hbcov := wordShape_filter_lt_covBy (count_eq_one_of_mem hw hb)
    rw [filter_eq_self.mpr fun x hx => decide_eq_true (hmax x hx)] at hbcov
    obtain rfl | hab := (hmin b hb).eq_or_lt
    · rwa [filter_congr fun x hx => decide_eq_decide.mpr
        (iff_of_false (hmax x hx).not_gt (hmin x hx).not_gt)]
    · have hlt : (w.filter (· < b)).length < n := by
        rw [← hn]
        exact length_filter_lt_length_iff_exists.mpr ⟨b, hb, by simp⟩
      have := ih _ hlt (hw.filter _) (by simpa [hab] using ha) (fun x hx => hmin x (by grind)) rfl
      rw [filter_filter] at this
      simp only [← Bool.decide_and] at this
      obtain ⟨s, t, hs, ht, hst⟩ := exists_rowLen_wordShape_eq hab
        (fun x hx => ⟨hmin x hx, hmax x hx⟩) (count_eq_one_of_mem hw hb)
      exact ((YoungDiagram.covBy_and_covBy_iff_of_rowLen this hs ht hst _).mpr (.inr rfl)).2

/-- **Deleting the smallest letter removes one cell**: if `k` occurs once in a word, the shape of
the letters at least `k` covers the shape of the letters greater than `k` in Young's lattice. -/
theorem wordShape_filter_gt_covBy {w : List α} {k : α} (hk : w.count k = 1) :
    (w.filter (k < ·)).wordShape ⋖ (w.filter (k ≤ ·)).wordShape := by
  -- Number the letters by standardization, so that no letter is repeated.
  obtain ⟨n, f, v, hf, hnodup, hv, rfl⟩ : ∃ (n : ℕ) (f : Fin n → α) (v : List (Fin n)),
      Monotone f ∧ v.Nodup ∧ (v.Pairwise fun x y => f x = f y → x ≤ y) ∧ v.map f = w :=
    ⟨w.length, w.get ∘ Tuple.sort w.get, ofFn (Tuple.standardize w.get),
      Tuple.monotone_sort w.get, nodup_ofFn.mpr (Tuple.standardize w.get).injective,
      Tuple.pairwise_ofFn_standardize w.get,
      by simp [map_ofFn, Function.comp_def, Tuple.standardize_def]⟩
  have hmap (p : α → Prop) [DecidablePred p] :
      ((v.map f).filter p).wordShape = (v.filter fun x => p (f x)).wordShape := by
    rw [filter_map]
    exact wordShape_map hf (hv.filter _)
  obtain ⟨c, hc⟩ : ∃ c, v.filter (fun x => f x = k) = [c] := by
    rw [← length_eq_one_iff, ← hk, count_eq_countP, countP_map, countP_eq_length_filter]
    exact congrArg length (filter_congr fun x _ => (Bool.beq_eq_decide_eq (f x) k).symm)
  have hc' (x) : x ∈ v ∧ f x = k ↔ x = c := by simpa using congrArg (x ∈ ·) hc
  obtain ⟨hcv, hck⟩ := (hc' c).mpr rfl
  have hle (x) (hx : x ∈ v) : k ≤ f x ↔ c ≤ x := by
    refine ⟨fun h => ?_, fun h => hck ▸ hf h⟩
    obtain h | h := h.eq_or_lt
    · exact ((hc' x).mp ⟨hx, h.symm⟩).ge
    · exact (hf.reflect_lt (hck ▸ h)).le
  have hlt (x) (hx : x ∈ v) : k < f x ↔ c < x := by
    have := hc' x
    grind
  have hfilter : (v.filter (c ≤ ·)).filter (c < ·) = v.filter (c < ·) := by
    rw [filter_filter]
    exact filter_congr fun x _ => by grind
  have := (hnodup.filter (c ≤ ·)).wordShape_filter_gt_covBy (a := c) (by simp [hcv]) (by simp)
  rw [hfilter] at this
  rwa [hmap, hmap, filter_congr fun x hx => decide_eq_decide.mpr (hle x hx),
    filter_congr fun x hx => decide_eq_decide.mpr (hlt x hx)]

/-- **The local rule for words**: let `a < b` be letters that occur once each in a word. The
diagrams strictly between the shape of the letters in the open interval from `a` to `b` and the
shape of those in the closed interval are exactly the shapes of the letters in the two half-open
intervals, which may coincide. -/
theorem covBy_and_covBy_wordShape_filter_iff {w : List α} {a b : α} (hab : a < b)
    (ha : w.count a = 1) (hb : w.count b = 1) (κ : YoungDiagram) :
    (w.filter fun x => a < x ∧ x < b).wordShape ⋖ κ ∧
        κ ⋖ (w.filter fun x => a ≤ x ∧ x ≤ b).wordShape ↔
      κ = (w.filter fun x => a ≤ x ∧ x < b).wordShape ∨
        κ = (w.filter fun x => a < x ∧ x ≤ b).wordShape := by
  have h (p q r : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
      (hpq : ∀ x, q x ∧ p x ↔ r x) : (w.filter p).filter q = w.filter r := by
    simp [filter_filter, ← hpq]
  have h₁ := h (fun x => a ≤ x ∧ x ≤ b) (fun x => a < x ∧ x < b) (fun x => a < x ∧ x < b) (by grind)
  have h₂ := h (fun x => a ≤ x ∧ x ≤ b) (· < b) (fun x => a ≤ x ∧ x < b) (by grind)
  have h₃ := h (fun x => a ≤ x ∧ x ≤ b) (a < ·) (fun x => a < x ∧ x ≤ b) (by grind)
  have h₄ := h (· < b) (a < ·) (fun x => a < x ∧ x < b) (by grind)
  have h₅ := h (· < b) (a ≤ ·) (fun x => a ≤ x ∧ x < b) (by grind)
  obtain ⟨s, t, hs, ht, hst⟩ := exists_rowLen_wordShape_eq hab
    (w := w.filter fun x => a ≤ x ∧ x ≤ b) (by simp) (by rw [count_filter (by simp [hab.le]), hb])
  rw [h₂] at hs hst
  rw [h₁, h₃] at ht
  rw [h₁] at hst
  refine YoungDiagram.covBy_and_covBy_iff_of_rowLen ?_ hs ht hst κ
  rw [← h₄, ← h₅]
  exact wordShape_filter_gt_covBy (by rw [count_filter (by simpa using hab), ha])

/-! ### The triangle of shapes -/

variable {u w : List ℕ} {k j : ℕ}

/-- The **triangle of shapes** of a word of natural numbers: the shape of the insertion tableau of
the letters in the interval `[k, j)`. -/
def shapeTriangle (w : List ℕ) (k j : ℕ) : YoungDiagram :=
  (w.filter fun x => k ≤ x ∧ x < j).wordShape

/-- The defining equation of the triangle of shapes. -/
theorem shapeTriangle_def (w : List ℕ) (k j : ℕ) :
    w.shapeTriangle k j = (w.filter fun x => k ≤ x ∧ x < j).wordShape := (rfl)

/-- The triangle of the empty word consists of empty diagrams. -/
@[simp]
theorem shapeTriangle_nil (k j : ℕ) : ([] : List ℕ).shapeTriangle k j = ⊥ := by
  simp [shapeTriangle_def]

/-- If all letters of the word lie in `[k, j)`, the diagram at `(k, j)` is the shape of the word. -/
theorem shapeTriangle_of_forall_mem (h : ∀ x ∈ w, k ≤ x ∧ x < j) :
    w.shapeTriangle k j = w.wordShape := by
  rw [shapeTriangle_def, filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)]

/-- On and below the diagonal, the triangle of shapes consists of empty diagrams. -/
@[simp]
theorem shapeTriangle_of_le (w : List ℕ) (h : j ≤ k) : w.shapeTriangle k j = ⊥ := by
  rw [shapeTriangle_def, filter_eq_nil_iff.mpr (by grind), wordShape_nil]

/-- The diagram at `(k, j)` has one cell for each letter in `[k, j)`. -/
@[simp]
theorem card_shapeTriangle (w : List ℕ) (k j : ℕ) :
    (w.shapeTriangle k j).card = w.countP fun x => k ≤ x ∧ x < j := by
  rw [shapeTriangle_def, card_wordShape, countP_eq_length_filter]

/-- **Knuth equivalent words have the same triangle of shapes.** -/
theorem KnuthEquiv.shapeTriangle_eq (h : KnuthEquiv u w) (k j : ℕ) :
    u.shapeTriangle k j = w.shapeTriangle k j :=
  (h.filter (by
    simpa only [decide_eq_true_eq, Set.Ico_def] using Set.ordConnected_Ico)).wordShape_eq

/-- Row `r` of the diagram at `(0, j)` has as many cells as row `r` of the insertion tableau has
entries less than `j`. -/
theorem rowLen_shapeTriangle_zero_left (w : List ℕ) (j r : ℕ) :
    (w.shapeTriangle 0 j).rowLen r = ((robinsonSchensted w).1.getD r []).countP (· < j) := by
  simp only [shapeTriangle_def, Nat.zero_le, true_and]
  refine rowLen_wordShape_filter ?_ w r
  simpa only [decide_eq_true_eq, Set.Iio_def] using IsLowerSet.Iio j

/-- If `k ≤ j` and the letter `j` occurs once, raising the upper bound of the interval `[k, j)` to
`j + 1` adds one cell. -/
theorem shapeTriangle_covBy_succ_right (hkj : k ≤ j) (hj : w.count j = 1) :
    w.shapeTriangle k j ⋖ w.shapeTriangle k (j + 1) := by
  have := wordShape_filter_lt_covBy (w := w.filter (k ≤ ·)) (k := j)
    (by rw [count_filter (by simpa using hkj), hj])
  simpa [filter_filter, shapeTriangle_def, Nat.lt_succ_iff, Bool.and_comm] using this

/-- If `k < j` and the letter `k` occurs once, raising the lower bound of the interval `[k, j)` to
`k + 1` removes one cell. -/
theorem shapeTriangle_succ_left_covBy (hkj : k < j) (hk : w.count k = 1) :
    w.shapeTriangle (k + 1) j ⋖ w.shapeTriangle k j := by
  have := wordShape_filter_gt_covBy (w := w.filter (· < j)) (k := k)
    (by rw [count_filter (by simpa using hkj), hk])
  simpa [filter_filter, shapeTriangle_def, Nat.succ_le_iff] using this

/-- **The local rule for the triangle of shapes**: if `k < j` occur once each in the word, the
diagrams strictly between those at `(k + 1, j)` and `(k, j + 1)` are exactly the diagrams at
`(k, j)` and `(k + 1, j + 1)`, which may coincide. -/
theorem covBy_and_covBy_shapeTriangle_iff (hkj : k < j) (hk : w.count k = 1)
    (hj : w.count j = 1) (κ : YoungDiagram) :
    w.shapeTriangle (k + 1) j ⋖ κ ∧ κ ⋖ w.shapeTriangle k (j + 1) ↔
      κ = w.shapeTriangle k j ∨ κ = w.shapeTriangle (k + 1) (j + 1) := by
  simpa only [shapeTriangle_def, Nat.lt_succ_iff, Nat.succ_le_iff] using
    covBy_and_covBy_wordShape_filter_iff hkj hk hj κ

/-- **The diagrams `w.shapeTriangle 0 j` determine the word up to Knuth equivalence**, and so they
determine the whole triangle. -/
theorem knuthEquiv_iff_forall_shapeTriangle_zero_left_eq :
    KnuthEquiv u w ↔ ∀ j, u.shapeTriangle 0 j = w.shapeTriangle 0 j := by
  refine ⟨fun h j => h.shapeTriangle_eq 0 j, fun h => ?_⟩
  refine knuthEquiv_iff_forall_wordShape_filter_le_eq.mpr fun a => ?_
  simpa [shapeTriangle_def, Nat.lt_succ_iff] using h (a + 1)

end List
