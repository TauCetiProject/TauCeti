/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Combinatorics.Young.Schensted.WordShape

import TauCeti.Combinatorics.Young.Schensted.Bumping
import TauCeti.Data.List.Standardize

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

The tableaux are compared without slides. Deleting the smallest letter `a` from a tableau amounts to
inserting the rest of its first row into the lower rows. By the row bumping lemma the largest
letter `b` leaves its row at most once in the course of these insertions. So `b` ends in the row
of the original tableau in which it was, or one row higher and then in the same column.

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

/-! ### The largest letter during the insertion of a weakly increasing word -/

/-- Inserting a letter less than `b` into rows with entries less than `b` keeps this bound. -/
private theorem lt_of_mem_flatten_rowInsert {b x z : α} {rows : List (List α)} (hx : x < b)
    (h : ∀ y ∈ rows.flatten, y < b) (hz : z ∈ (rowInsert x rows).flatten) : z < b := by
  obtain rfl | hz := mem_cons.mp ((flatten_rowInsert_perm x _).mem_iff.mp hz)
  · exact hx
  · exact h z hz

/-- After the insertion of `x`, the insertion of further weakly increasing letters leaves a larger
letter `b` at the end of its row `s`, if the insertion of `x` ended above row `s`. -/
private theorem foldl_rowInsert_appendToRow_of_rowInsertIndex_lt {b : α} {s : ℕ} {x : α}
    {xs : List α} {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hs : rowInsertIndex x rows < s) (hs' : s ≤ (rowInsert x rows).length)
    (hxs : (x :: xs).SortedLE) (hb : ∀ y ∈ xs, y < b)
    (h : ∀ z ∈ (rowInsert x rows).flatten, z < b) :
    s ≤ (xs.foldl (fun T y => rowInsert y T) (rowInsert x rows)).length ∧
      xs.foldl (fun T y => rowInsert y T) (appendToRow b s (rowInsert x rows)) =
        appendToRow b s (xs.foldl (fun T y => rowInsert y T) (rowInsert x rows)) := by
  induction xs generalizing x rows with
  | nil => exact ⟨hs', rfl⟩
  | cons y xs ih =>
    have hxy : x ≤ y := by grind
    have hy : rowInsertIndex y (rowInsert x rows) < s :=
      (rowInsertIndex_le_of_le hrows.sortedLE hxy).trans_lt hs
    rw [foldl_cons, foldl_cons, rowInsert_appendToRow (hb y mem_cons_self) h, ite_eq_right hy.ne]
    have hs'' := le_length_rowInsert y hs'
    rw [ite_eq_right hy.ne] at hs''
    exact ih (hrows.rowInsert x) hy hs'' (by grind) (fun z hz => hb z (mem_cons_of_mem _ hz))
      fun _ => lt_of_mem_flatten_rowInsert (hb y mem_cons_self) h

/-- The insertion of a weakly increasing word into a tableau leaves a larger letter `b`, at the end
of row `s`, in its cell or moves it to the next row. -/
private theorem exists_foldl_rowInsert_appendToRow {b : α} {s : ℕ} {xs : List α}
    {rows : List (List α)} (hrows : rows.IsTableauRows) (hs : s ≤ rows.length)
    (hxs : xs.SortedLE) (hb : ∀ y ∈ xs, y < b) (h : ∀ z ∈ rows.flatten, z < b) :
    ∃ t ≤ (xs.foldl (fun T y => rowInsert y T) rows).length,
      xs.foldl (fun T y => rowInsert y T) (appendToRow b s rows) =
        appendToRow b t (xs.foldl (fun T y => rowInsert y T) rows) ∧
      (t = s + 1 ∨ t = s ∧ ((xs.foldl (fun T y => rowInsert y T) rows).getD s []).length =
        (rows.getD s []).length) := by
  induction xs generalizing rows with
  | nil => exact ⟨s, hs, rfl, .inr ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    have h' : ∀ z ∈ (rowInsert x rows).flatten, z < b := fun _ =>
      lt_of_mem_flatten_rowInsert (hb x mem_cons_self) h
    have hle := le_length_rowInsert x hs
    have hb' : ∀ y ∈ xs, y < b := fun y hy => hb y (mem_cons_of_mem _ hy)
    simp only [foldl_cons]
    rw [rowInsert_appendToRow (hb x mem_cons_self) h]
    by_cases hx : rowInsertIndex x rows = s
    · rw [ite_eq_left hx] at hle ⊢
      obtain ⟨hlen, heq⟩ :=
        foldl_rowInsert_appendToRow_of_rowInsertIndex_lt hrows (by omega) hle hxs hb' h'
      exact ⟨s + 1, hlen, heq, .inl rfl⟩
    · rw [ite_eq_right hx] at hle ⊢
      obtain ⟨t, ht, heq, hts⟩ := ih (hrows.rowInsert x) hle (by grind) hb' h'
      exact ⟨t, ht, heq, by rwa [length_getD_rowInsert, ite_eq_right (Ne.symm hx), add_zero] at hts⟩

/-! ### Deleting the smallest letter of a tableau -/

/-- Deleting the first entry `a` of a tableau, if all other entries are larger, amounts to inserting
the rest of the first row into the lower rows. -/
private theorem robinsonSchensted_filter_gt_rowsKnuthReadingWord_cons_fst {a : α} {row : List α}
    {rows : List (List α)} (hrows : rows.IsTableauRows) (ha : ∀ z ∈ row, a < z)
    (ha' : ∀ z ∈ rows.flatten, a < z) :
    (robinsonSchensted (((a :: row) :: rows).rowsKnuthReadingWord.filter (a < ·))).1 =
      row.foldl (fun T y => rowInsert y T) rows := by
  rw [rowsKnuthReadingWord_cons, filter_append, filter_cons_of_neg (by simp),
    filter_eq_self.mpr fun z hz => decide_eq_true (ha' z (by simpa using hz)),
    filter_eq_self.mpr (by simpa using ha), robinsonSchensted_append_fst,
    hrows.robinsonSchensted_rowsKnuthReadingWord]

/-- When the smallest letter `a` of a tableau is deleted, the largest letter `b`, at the end of row
`s`, stays in its row or moves up by one cell. -/
private theorem exists_robinsonSchensted_filter_gt_appendToRow {a b : α} {s : ℕ} {row : List α}
    {rows : List (List α)} (hs : s ≤ rows.length + 1) (hab : a < b)
    (h : ((a :: row) :: rows).IsTableauRows)
    (h' : (appendToRow b s ((a :: row) :: rows)).IsTableauRows)
    (hb : ∀ z ∈ ((a :: row) :: rows).flatten, z < b) (ha : ∀ z ∈ row, a < z) :
    ∃ t ≤ (row.foldl (fun T y => rowInsert y T) rows).length,
      (robinsonSchensted
        ((appendToRow b s ((a :: row) :: rows)).rowsKnuthReadingWord.filter (a < ·))).1 =
          appendToRow b t (row.foldl (fun T y => rowInsert y T) rows) ∧
      (t = s ∨ s = t + 1 ∧ ((row.foldl (fun T y => rowInsert y T) rows).getD t []).length =
        (((a :: row) :: rows).getD s []).length) := by
  have ha' (z : α) (hz : z ∈ rows.flatten) : a < z := h.lt_of_mem_flatten hz
  have hrow (z : α) (hz : z ∈ row) : z < b := hb z (by simp [hz])
  have hrows (z : α) (hz : z ∈ rows.flatten) : z < b := hb z (by
    rw [flatten_cons]; exact mem_append_right _ hz)
  cases s with
  | zero =>
    refine ⟨0, Nat.zero_le _, ?_, .inl rfl⟩
    rw [appendToRow_zero_cons, cons_append,
      robinsonSchensted_filter_gt_rowsKnuthReadingWord_cons_fst h.tail
        (by simpa [or_imp, forall_and, hab] using ha) ha', foldl_append]
    refine rowInsert_of_forall_le fun z hz => ?_
    rw [← h.tail.robinsonSchensted_rowsKnuthReadingWord, ← robinsonSchensted_append_fst,
      headD_eq_getD] at hz
    obtain hz | hz := mem_append.mp
      ((flatten_robinsonSchensted_fst_perm _).mem_iff.mp (mem_flatten_of_mem_getD hz))
    · exact (hrows z (by simpa using hz)).le
    · exact (hrow z hz).le
  | succ s =>
    rw [appendToRow_succ_cons] at h' ⊢
    obtain ⟨t, ht, heq, hts⟩ := exists_foldl_rowInsert_appendToRow h.tail (s := s) (by omega)
      (sortedLE_cons.mp (h.sortedLE _ mem_cons_self)).2 hrow hrows
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← heq, robinsonSchensted_filter_gt_rowsKnuthReadingWord_cons_fst h'.tail ha
        fun z hz => h'.lt_of_mem_flatten hz]
    · rw [getD_cons_succ]
      obtain rfl | ⟨rfl, hts⟩ := hts
      · exact .inl rfl
      · exact .inr ⟨rfl, hts⟩

/-- If the smallest letter `a` of a tableau occurs once, it is the first entry of the first row, and
the other entries of this row are larger. -/
private theorem exists_eq_cons_cons_of_count_eq_one {a : α} {T : List (List α)}
    (hT : T.IsTableauRows) (hcount : T.flatten.count a = 1) (hmin : ∀ z ∈ T.flatten, a ≤ z) :
    ∃ row rows, T = (a :: row) :: rows ∧ ∀ z ∈ row, a < z := by
  have hmem : a ∈ T.flatten := count_pos_iff.mp (hcount ▸ one_pos)
  obtain _ | ⟨_ | ⟨a', row⟩, rows⟩ := T
  · simp at hmem
  · exact absurd mem_cons_self hT.nil_notMem
  obtain rfl : a = a' := by
    refine (hmin a' (by simp)).antisymm ?_
    obtain hmem | hmem := mem_append.mp hmem
    · obtain rfl | hmem := mem_cons.mp hmem
      · exact le_rfl
      · exact rel_of_pairwise_cons (hT.sortedLE _ mem_cons_self).pairwise hmem
    · exact (hT.lt_of_mem_flatten hmem).le
  refine ⟨row, rows, rfl, fun z hz => (hmin z (by simp [hz])).lt_of_ne fun h => ?_⟩
  have := count_pos_iff.mpr (h ▸ hz)
  simp only [flatten_cons, cons_append, count_cons_self, count_append] at hcount
  omega

/-- Let `a` be the smallest and `b` the largest letter of a word, each occurring once. The cell of
`b` in the insertion tableau lies in some row `s`, and after the deletion of `a` in some row `t`.
Either `t = s`, or `s = t + 1` and the two cells lie in the same column. -/
private theorem exists_rowLen_wordShape_eq {w : List α} {a b : α} (hab : a < b)
    (hw : ∀ x ∈ w, a ≤ x ∧ x ≤ b) (ha : w.count a = 1) (hb : w.count b = 1) :
    ∃ s t, (∀ i, w.wordShape.rowLen i =
          (w.filter (· < b)).wordShape.rowLen i + if i = s then 1 else 0) ∧
      (∀ i, (w.filter (a < ·)).wordShape.rowLen i =
          (w.filter fun x => a < x ∧ x < b).wordShape.rowLen i + if i = t then 1 else 0) ∧
      (t = s ∨ s = t + 1 ∧ (w.filter fun x => a < x ∧ x < b).wordShape.rowLen t =
        (w.filter (· < b)).wordShape.rowLen s) := by
  obtain ⟨s, hs, heq⟩ := exists_robinsonSchensted_filter_le_fst_eq_appendToRow hb
  rw [filter_eq_self.mpr fun x hx => decide_eq_true (hw x hx).2] at heq
  have hflat (z : α) (hz : z ∈ (robinsonSchensted (w.filter (· < b))).1.flatten) :
      z ∈ w ∧ z < b := by
    simpa using (flatten_robinsonSchensted_fst_perm _).mem_iff.mp hz
  have hcount : (robinsonSchensted (w.filter (· < b))).1.flatten.count a = 1 := by
    rw [(flatten_robinsonSchensted_fst_perm _).count_eq, count_filter (by simpa using hab), ha]
  have hT := isTableauRows_robinsonSchensted_fst (w.filter (· < b))
  have hKnuth := knuthEquiv_rowsKnuthReadingWord_robinsonSchensted (w.filter (· < b))
  have hKnuth' := knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w
  rw [heq] at hKnuth'
  have hlen := rowLen_wordShape (w.filter (· < b))
  have hfilter : (w.filter fun x => a < x ∧ x < b) = (w.filter (· < b)).filter (a < ·) := by
    rw [filter_filter]
    exact filter_congr fun x _ => by simp
  have hT' := isTableauRows_robinsonSchensted_fst w
  have hwlen := rowLen_wordShape w
  rw [heq] at hT' hwlen
  generalize (robinsonSchensted (w.filter (· < b))).1 = T at *
  obtain ⟨row, rows, rfl, ha'⟩ :=
    exists_eq_cons_cons_of_count_eq_one hT hcount fun z hz => (hw z (hflat z hz).1).1
  obtain ⟨t, ht, hta, hts⟩ := exists_robinsonSchensted_filter_gt_appendToRow hs hab hT hT'
    (fun z hz => (hflat z hz).2) ha'
  have hIoi : {x | decide (a < x) = true}.OrdConnected := by
    simpa only [decide_eq_true_eq, Set.Ioi_def] using Set.ordConnected_Ioi
  have hU := (hKnuth'.filter hIoi).robinsonSchensted_fst_eq.trans hta
  have hV := (hKnuth.filter hIoi).robinsonSchensted_fst_eq.trans
    (robinsonSchensted_filter_gt_rowsKnuthReadingWord_cons_fst hT.tail ha'
      fun z hz => hT.lt_of_mem_flatten hz)
  rw [← hfilter] at hV
  refine ⟨s, t, fun i => ?_, fun i => ?_, ?_⟩
  · rw [hwlen, hlen, length_getD_appendToRow b hs]
  · rw [rowLen_wordShape, hU, rowLen_wordShape, hV, length_getD_appendToRow b ht]
  · rwa [rowLen_wordShape, hV, hlen]

/-- The local rule for the smallest letter `a` and the largest letter `b` of a word, each
occurring once, supposing that deleting `a` from the word without `b` removes one cell from the
shape. -/
private theorem covBy_and_covBy_wordShape_iff {w : List α} {a b : α} (hab : a < b)
    (hw : ∀ x ∈ w, a ≤ x ∧ x ≤ b) (ha : w.count a = 1) (hb : w.count b = 1)
    (hcov : (w.filter fun x => a < x ∧ x < b).wordShape ⋖ (w.filter (· < b)).wordShape)
    (κ : YoungDiagram) :
    (w.filter fun x => a < x ∧ x < b).wordShape ⋖ κ ∧ κ ⋖ w.wordShape ↔
      κ = (w.filter (· < b)).wordShape ∨ κ = (w.filter (a < ·)).wordShape := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_rowLen_wordShape_eq hab hw ha hb
  obtain ⟨hd, hD⟩ := YoungDiagram.isAddable_and_eq_addCell_iff.mpr hs
  obtain ⟨hc, hC⟩ := YoungDiagram.isAddable_and_eq_addCell_iff.mpr ht
  obtain ⟨x, hx, hB⟩ := YoungDiagram.covBy_iff.mp hcov
  rw [hD, hC]
  rw [hB] at hd hst ⊢
  generalize (w.filter fun x => a < x ∧ x < b).wordShape = μ at *
  rw [hx.covBy_and_covBy_addCell_addCell_iff hd]
  -- Either the largest letter keeps its cell, or its old cell cannot be added before `x`.
  suffices YoungDiagram.IsAddable μ (s, (μ.addCell x).rowLen s) ∧
      (s, (μ.addCell x).rowLen s) = (t, μ.rowLen t) ∨
      ¬ YoungDiagram.IsAddable μ (s, (μ.addCell x).rowLen s) ∧ x = (t, μ.rowLen t) by
    grind
  obtain rfl | ⟨rfl, hst⟩ := hst
  · by_cases hxt : x.1 = t
    · refine .inr ⟨fun h => hd.notMem ?_, hx.eq_of_fst_eq hc hxt⟩
      rw [h.eq_of_fst_eq hx hxt.symm]
      exact YoungDiagram.mem_addCell_self μ x
    · have : (μ.addCell x).rowLen t = μ.rowLen t := by
        rw [hx.rowLen_addCell, ite_eq_right hxt]
      exact .inl (by simpa only [this, and_true] using hc)
  · rw [← hst] at hd ⊢
    refine .inr ⟨fun h => hc.notMem (h.mem_above rfl), ?_⟩
    exact ((hx.mem_addCell_iff.mp (hd.mem_above rfl)).resolve_left hc.notMem).symm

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
      exact ((covBy_and_covBy_wordShape_iff hab (fun x hx => ⟨hmin x hx, hmax x hx⟩)
        (count_eq_one_of_mem hw ha) (count_eq_one_of_mem hw hb) this _).mpr (.inr rfl)).2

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
  have := covBy_and_covBy_wordShape_iff hab (w := w.filter fun x => a ≤ x ∧ x ≤ b) (by simp)
    (by rw [count_filter (by simp [hab.le]), ha]) (by rw [count_filter (by simp [hab.le]), hb])
    (by
      rw [h₁, h₂, ← h₄, ← h₅]
      exact wordShape_filter_gt_covBy (by rw [count_filter (by simpa using hab), ha])) κ
  rwa [h₁, h₂, h₃] at this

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
theorem shapeTriangle_of_le (w : List ℕ) (h : j ≤ k) : w.shapeTriangle k j = ⊥ := by
  rw [shapeTriangle_def, filter_eq_nil_iff.mpr (by grind), wordShape_nil]

/-- The diagonal of the triangle of shapes consists of empty diagrams. -/
@[simp]
theorem shapeTriangle_self (w : List ℕ) (k : ℕ) : w.shapeTriangle k k = ⊥ :=
  w.shapeTriangle_of_le le_rfl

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
