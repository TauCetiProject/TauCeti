/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.KnuthReadingWord
public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Basic
import Mathlib.Data.List.Intervals

/-!
# Slides preserve the Knuth class of the reading word

An inward slide of a semistandard skew tableau changes its Knuth reading word to a Knuth equivalent
one (`TauCeti.SkewSemistandardYoungTableau.knuthEquiv_knuthReadingWord_slide`). So the slide does
not change the insertion tableau of the reading word
(`TauCeti.SkewSemistandardYoungTableau.robinsonSchensted_knuthReadingWord_slide_fst`), and by
iteration neither does any sequence of slides.

For example, the tableau with rows `· 1` and `1 2` has the reading word `1 2 1`, and its slide into
the cell `(0, 0)` has rows `1 1` and `2` and the reading word `2 1 1`. Both words have the insertion
tableau with rows `1 1` and `2`.

The proof follows the hole. When the hole moves to the right, the word does not change. When it
moves down, an entry `k` moves from a row to the row above it, and the words of these two rows
change by a two-row exchange (`TauCeti.knuthEquiv_two_row_exchange`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1, Proposition 2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Lemma A1.2.3, pp. 420--421.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The main theorem and its proof, one move of
  the hole at a time, follow
  `EnumerativeCombinatorics.knuthEquiv_readingWord_jdtSlide_of_isInnerBox` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/SlideKnuth.lean`, with the moves
  `EnumerativeCombinatorics.readingWord_slide_right` and
  `EnumerativeCombinatorics.knuthEquiv_readingWord_slide_down`. There the entries are distinct;
  here they may be repeated.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List YoungDiagram

variable {inner outer : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {b c : ℕ × ℕ}

/-! ### Words of rows -/

/-- The entries in the columns `m ≤ j < n` of row `i`, read from left to right. -/
private def rowSegment (i m n : ℕ) : List ℕ := (Ico m n).map (T i)

/-- The entries of row `i` of a skew tableau, read from left to right. -/
private def rowWord (i : ℕ) : List ℕ := T.rowSegment i (inner.rowLen i) (outer.rowLen i)

private theorem rowWord_eq_map_range' (i : ℕ) :
    T.rowWord i = (range' (inner.rowLen i) (outer.rowLen i - inner.rowLen i)).map (T i) := by
  rw [rowWord, rowSegment, Ico]

private theorem rowSegment_self (i m : ℕ) : T.rowSegment i m m = [] := by simp [rowSegment]

private theorem rowSegment_append {i m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    T.rowSegment i m n ++ T.rowSegment i n k = T.rowSegment i m k := by
  rw [rowSegment, rowSegment, ← map_append, Ico.append_consecutive hmn hnk, rowSegment]

private theorem rowSegment_eq_append_cons {i m j k : ℕ} (hmj : m ≤ j) (hjk : j < k) :
    T.rowSegment i m k = T.rowSegment i m j ++ T i j :: T.rowSegment i (j + 1) k := by
  rw [← T.rowSegment_append hmj hjk.le, rowSegment, rowSegment, Ico.eq_cons hjk, map_cons,
    rowSegment]

private theorem sortedLE_rowSegment {i m n : ℕ} (hn : n ≤ outer.rowLen i) :
    (T.rowSegment i m n).SortedLE := by
  rw [rowSegment, sortedLE_iff_pairwise, pairwise_map]
  refine (Ico.pairwise_lt m n).imp_of_mem fun _ hk hjk => T.row_weak hjk ?_
  exact mem_iff_lt_rowLen.mpr ((Ico.mem.mp hk).2.trans_le hn)

/-- Segments of rows of two skew tableaux are compared column by column. -/
private theorem forall₂_rowSegment {inner' outer' : YoungDiagram}
    (T' : SkewSemistandardYoungTableau inner' outer') {i i' m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → T i j < T' i' j) :
    Forall₂ (· < ·) (T.rowSegment i m n) (T'.rowSegment i' m n) := by
  rw [rowSegment, rowSegment, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
  exact fun j hj => h j (Ico.mem.mp hj).1 (Ico.mem.mp hj).2

/-- The Knuth reading word, split at row `i`. -/
private theorem knuthReadingWord_eq_append (i : ℕ) {n : ℕ} (hn : outer.colLen 0 ≤ n) :
    T.knuthReadingWord = (Ico (i + 1) n).reverse.flatMap T.rowWord ++ T.rowWord i ++
      (Ico 0 i).reverse.flatMap T.rowWord := by
  -- Rows from `n` on are empty, so `n` may be replaced by a number greater than `i`.
  have hi : i < max (i + 1) n := by omega
  have hIco : Ico (i + 1) n = Ico (i + 1) (max (i + 1) n) := by
    rw [Ico, Ico, show max (i + 1) n - (i + 1) = n - (i + 1) by omega]
  have h : T.knuthReadingWord = (range (max (i + 1) n)).reverse.flatMap T.rowWord := by
    rw [← T.flatMap_reverse_range_eq_knuthReadingWord (hn.trans (le_max_right (i + 1) n)),
      funext T.rowWord_eq_map_range']
  rw [h, hIco, ← Ico.zero_bot, ← Ico.append_consecutive i.zero_le hi.le, Ico.eq_cons hi]
  simp

/-! ### The words during a slide -/

/-- A slide does not change the entries of a row in columns where its path does not meet the
row. -/
private theorem rowSegment_slide (hb : inner.IsCorner b) {i m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → (i, j) ∉ T.slidePath b) :
    (T.slide hb).rowSegment i m n = T.rowSegment i m n := by
  rw [rowSegment, rowSegment, map_inj_left]
  exact fun j hj => slide_apply_of_notMem hb (h j (Ico.mem.mp hj).1 (Ico.mem.mp hj).2)

/-- A slide does not change the word of a row that its path does not meet. -/
private theorem rowWord_slide (hb : inner.IsCorner b) {i : ℕ}
    (hi : ∀ j, (i, j) ∉ T.slidePath b) : (T.slide hb).rowWord i = T.rowWord i := by
  have h₁ : b.1 ≠ i := fun h => hi b.2 (h ▸ T.mem_slidePath_self b)
  have h₂ : (T.slideHole b).1 ≠ i := by
    rintro rfl
    exact hi _ (T.slideHole_mem_slidePath b)
  rw [rowWord, hb.rowLen_erase, (T.isCorner_slideHole (T.le hb.mem)).rowLen_erase,
    ite_eq_right h₁, ite_eq_right h₂]
  exact T.rowSegment_slide hb fun j _ _ => hi j

/-- The reading word when the hole is at the cell `c` of its path: the rows below `c` are those of
`T`, the rows above `c` are those of the slid tableau, and in the row of `c` the entries to the left
of `c` are those of the slid tableau and the entries to the right of `c` those of `T`. -/
private def holeWord (hb : inner.IsCorner b) (c : ℕ × ℕ) : List ℕ :=
  (Ico (c.1 + 1) (outer.colLen 0)).reverse.flatMap T.rowWord ++
    ((T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
      T.rowSegment c.1 (c.2 + 1) (outer.rowLen c.1)) ++
    (Ico 0 c.1).reverse.flatMap (T.slide hb).rowWord

/-- At the start of the slide the word is that of `T`. -/
private theorem holeWord_self (hb : inner.IsCorner b) : T.holeWord hb b = T.knuthReadingWord := by
  have hleft : (T.slide hb).rowSegment b.1 ((inner.erase b).rowLen b.1) b.2 = [] := by
    rw [hb.rowLen_erase, ite_eq_left rfl, hb.rowLen_eq_snd_add_one, Nat.add_sub_cancel,
      rowSegment_self]
  rw [T.knuthReadingWord_eq_append b.1 le_rfl, holeWord, hleft, nil_append, rowWord,
    hb.rowLen_eq_snd_add_one]
  congr 1
  refine flatMap_congr fun i hi => T.rowWord_slide hb fun j hj => ?_
  have h₁ := (Prod.le_def.mp (le_of_mem_slidePath hj)).1
  have h₂ := (Ico.mem.mp (mem_reverse.mp hi)).2
  exact h₁.not_gt h₂

/-- At the end of the slide the word is that of the slid tableau. -/
private theorem holeWord_slideHole (hb : inner.IsCorner b) :
    T.holeWord hb (T.slideHole b) = (T.slide hb).knuthReadingWord := by
  have hh := T.isCorner_slideHole (T.le hb.mem)
  have hright : (outer.erase (T.slideHole b)).rowLen (T.slideHole b).1 = (T.slideHole b).2 := by
    rw [hh.rowLen_erase, ite_eq_left rfl, hh.rowLen_eq_snd_add_one, Nat.add_sub_cancel]
  rw [(T.slide hb).knuthReadingWord_eq_append _ (colLen_le_of_le (erase_le _ _) 0), holeWord,
    rowWord, hright, hh.rowLen_eq_snd_add_one, rowSegment_self, append_nil]
  congr 2
  refine flatMap_congr fun i hi => (T.rowWord_slide hb fun j hj => ?_).symm
  have h₁ := (Prod.le_def.mp (le_slideHole_of_mem_slidePath hj)).1
  have h₂ := (Ico.mem.mp (mem_reverse.mp hi)).1
  exact h₁.not_gt h₂

variable {T}

/-- In the row of a cell of the path, the inner diagram of the slid tableau ends to the left of that
cell. -/
private theorem rowLen_erase_le (hc : c ∈ T.slidePath b) :
    (inner.erase b).rowLen c.1 ≤ c.2 := by
  refine not_lt.mp fun h => ?_
  exact (mem_erase.mp (mem_iff_lt_rowLen.mpr h)).2 (le_of_mem_slidePath hc)

/-- A move of the hole to the right does not change the word. -/
private theorem holeWord_right (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1, c.2 + 1)) : T.holeWord hb (c.1, c.2 + 1) = T.holeWord hb c := by
  have hlt := mem_iff_lt_rowLen.mp (T.slideNext_eq_right_iff.mp hn).1
  have hS : T.slide hb c.1 c.2 = T c.1 (c.2 + 1) := by
    simpa [hn] using slide_apply_of_slideNext_ne hb hc (by simp [hn, Prod.ext_iff])
  rw [holeWord, holeWord, rowSegment_eq_append_cons _ (rowLen_erase_le hc) c.2.lt_succ_self,
    rowSegment_self, T.rowSegment_eq_append_cons le_rfl hlt, rowSegment_self, hS]
  simp

/-- When the hole moves down from `c`, its path has no cell to the right of `c` in the row
of `c`. -/
private theorem notMem_slidePath_right (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) {l : ℕ} (hl : c.2 < l) : (c.1, l) ∉ T.slidePath b := by
  intro h
  have hle := slideNext_le_of_mem_slidePath hc h (Prod.mk_lt_mk_iff_right.mpr hl)
  exact (Prod.mk_le_mk.mp (hn ▸ hle)).1.not_gt c.1.lt_succ_self

/-- For a cell `c` of the path, the row below `c` has no cell of the path to the left of the column
of `c`. -/
private theorem notMem_slidePath_left_below (hc : c ∈ T.slidePath b) {l : ℕ} (hl : l < c.2) :
    (c.1 + 1, l) ∉ T.slidePath b := by
  intro h
  rcases le_total_of_mem_slidePath hc h with h | h
  · exact (Prod.le_def.mp h).2.not_gt hl
  · exact (Prod.le_def.mp h).1.not_gt c.1.lt_succ_self

/-- When the hole moves down from `c`, the row of `c` in the slid tableau has the entry from below
`c` in the column of `c`, and the entries of `T` to the right of it. -/
private theorem rowSegment_slide_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) {n : ℕ} (h : c.2 < n) :
    (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) n =
      (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
        T (c.1 + 1) c.2 :: T.rowSegment c.1 (c.2 + 1) n := by
  have hk : T.slide hb c.1 c.2 = T (c.1 + 1) c.2 := by
    simpa [hn] using slide_apply_of_slideNext_ne hb hc (by simp [hn, Prod.ext_iff])
  rw [rowSegment_eq_append_cons _ (rowLen_erase_le hc) h, hk,
    T.rowSegment_slide hb fun l hl _ => notMem_slidePath_right hc hn hl]

/-- Let `c` be a cell of the path above a cell of the outer diagram. The entries of the slid tableau
to the left of `c`, in its row, are less than the entries of `T` below them. -/
private theorem slide_apply_lt_below (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hd : (c.1 + 1, c.2) ∈ outer) {l : ℕ} (hl : (inner.erase b).rowLen c.1 ≤ l) (hlc : l < c.2) :
    T.slide hb c.1 l < T (c.1 + 1) l := by
  have hoff := notMem_slidePath_left_below hc hlc
  rw [← slide_apply_of_notMem hb hoff]
  refine (T.slide hb).col_strict c.1.lt_succ_self
    (fun h => hl.not_gt (mem_iff_lt_rowLen.mp h)) ?_
  refine (T.isCorner_slideHole (T.le hb.mem)).mem_erase_iff.mpr
    ⟨outer.up_left_mem le_rfl hlc.le hd, fun h => hoff ?_⟩
  exact h ▸ T.slideHole_mem_slidePath b

/-- When the hole moves down from `c`, the slide vacates no cell of the row of `c`. -/
private theorem rowLen_erase_slideHole (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    (outer.erase (T.slideHole b)).rowLen c.1 = outer.rowLen c.1 := by
  have hd : (c.1 + 1, c.2) ∈ T.slidePath b := hn ▸ slideNext_mem_slidePath hc
  have hle := le_slideHole_of_mem_slidePath hd
  have hb := outer.isLowerSet (le_of_mem_slidePath hd) (T.slideNext_eq_below_iff.mp hn).1
  rw [(T.isCorner_slideHole hb).rowLen_erase,
    ite_eq_right (Nat.lt_of_succ_le (Prod.le_def.mp hle).1).ne']

/-- When the hole moves down from `c`, consider the columns in which the slid tableau has a cell in
the row of `c` and `T` has a cell in the row below it. In these columns, the words of the two rows
before and after the move are related by a two-row exchange. -/
private theorem knuthEquiv_common_columns_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    KnuthEquiv
      (T.rowSegment (c.1 + 1) ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1)) ++
        ((T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
          T.rowSegment c.1 (c.2 + 1) (outer.rowLen (c.1 + 1))))
      (T.rowSegment (c.1 + 1) ((inner.erase b).rowLen c.1) c.2 ++
        T.rowSegment (c.1 + 1) (c.2 + 1) (outer.rowLen (c.1 + 1)) ++
          (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1))) := by
  have hd := (T.slideNext_eq_below_iff.mp hn).1
  have hj := mem_iff_lt_rowLen.mp hd
  have hlower := T.sortedLE_rowSegment (i := c.1 + 1) (m := (inner.erase b).rowLen c.1) le_rfl
  have hupper := (T.slide hb).sortedLE_rowSegment (i := c.1) (m := (inner.erase b).rowLen c.1)
    ((outer.rowLen_anti c.1 (c.1 + 1) c.1.le_succ).trans (rowLen_erase_slideHole hc hn).ge)
  rw [T.rowSegment_eq_append_cons (rowLen_erase_le hc) hj] at hlower ⊢
  rw [rowSegment_slide_down hb hc hn hj] at hupper ⊢
  refine knuthEquiv_two_row_exchange hlower hupper
    ((T.slide hb).forall₂_rowSegment T fun _ => slide_apply_lt_below hb hc hd)
    (T.forall₂_rowSegment T fun l hl hle => T.col_strict c.1.lt_succ_self ?_
      (mem_iff_lt_rowLen.mpr hle))
  exact hb.notMem_of_lt ((le_of_mem_slidePath hc).trans_lt (Prod.mk_lt_mk_iff_right.mpr hl))

/-- When the hole moves down from `c`, the words of the row below `c` and the row of `c`, read in
this order, change to Knuth equivalent ones. -/
private theorem knuthEquiv_rows_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    KnuthEquiv
      ((T.slide hb).rowSegment (c.1 + 1) ((inner.erase b).rowLen (c.1 + 1)) c.2 ++
        T.rowSegment (c.1 + 1) (c.2 + 1) (outer.rowLen (c.1 + 1)) ++ (T.slide hb).rowWord c.1)
      (T.rowWord (c.1 + 1) ++ ((T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
        T.rowSegment c.1 (c.2 + 1) (outer.rowLen c.1))) := by
  have hj := mem_iff_lt_rowLen.mp (T.slideNext_eq_below_iff.mp hn).1
  have hs := rowLen_erase_le hc
  have hs' := (inner.erase b).rowLen_anti c.1 (c.1 + 1) c.1.le_succ
  have he := outer.rowLen_anti c.1 (c.1 + 1) c.1.le_succ
  have hin : inner.rowLen (c.1 + 1) = (inner.erase b).rowLen (c.1 + 1) := by
    have hbc := (Prod.le_def.mp (le_of_mem_slidePath hc)).1
    rw [hb.rowLen_erase, ite_eq_right (Nat.lt_succ_of_le hbc).ne]
  -- The entries outside the common columns are at the start of the lower row and at the end of the
  -- upper row, and they do not change.
  have h := ((knuthEquiv_common_columns_down hb hc hn).symm.append_left
    (T.rowSegment (c.1 + 1) ((inner.erase b).rowLen (c.1 + 1))
      ((inner.erase b).rowLen c.1))).append_right
    (T.rowSegment c.1 (outer.rowLen (c.1 + 1)) (outer.rowLen c.1))
  have hlower : T.rowWord (c.1 + 1) =
      T.rowSegment (c.1 + 1) ((inner.erase b).rowLen (c.1 + 1)) ((inner.erase b).rowLen c.1) ++
        T.rowSegment (c.1 + 1) ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1)) := by
    rw [rowWord, hin, T.rowSegment_append hs' (hs.trans hj.le)]
  have hupper : (T.slide hb).rowWord c.1 =
      (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1)) ++
        T.rowSegment c.1 (outer.rowLen (c.1 + 1)) (outer.rowLen c.1) := by
    rw [rowWord, rowLen_erase_slideHole hc hn, ← rowSegment_append _ (hs.trans hj.le) he,
      T.rowSegment_slide hb fun l hl _ => notMem_slidePath_right hc hn (hj.trans_le hl)]
  rw [hlower, hupper, T.rowSegment_slide hb fun l _ hl => notMem_slidePath_left_below hc hl,
    ← T.rowSegment_append hs' hs, ← T.rowSegment_append (Nat.succ_le_of_lt hj) he]
  simpa using h

/-- A move of the hole down gives a Knuth equivalent word. -/
private theorem knuthEquiv_holeWord_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    KnuthEquiv (T.holeWord hb (c.1 + 1, c.2)) (T.holeWord hb c) := by
  have hlt : c.1 + 1 < outer.colLen 0 :=
    lt_colLen_zero_of_mem (T.slideNext_eq_below_iff.mp hn).1
  have h := ((knuthEquiv_rows_down hb hc hn).append_left
    ((Ico (c.1 + 1 + 1) (outer.colLen 0)).reverse.flatMap T.rowWord)).append_right
    ((Ico 0 c.1).reverse.flatMap (T.slide hb).rowWord)
  rw [holeWord, holeWord, Ico.succ_top c.1.zero_le, Ico.eq_cons hlt]
  simpa using h

variable (T) in
/-- **A slide preserves the Knuth class of the Knuth reading word.** -/
theorem knuthEquiv_knuthReadingWord_slide (hb : inner.IsCorner b) :
    KnuthEquiv (T.slide hb).knuthReadingWord T.knuthReadingWord := by
  suffices h : ∀ c ∈ T.slidePath b, KnuthEquiv (T.slide hb).knuthReadingWord (T.holeWord hb c) by
    simpa [holeWord_self] using h b (T.mem_slidePath_self b)
  intro c
  induction c using T.slidePath_induction with
  | stop c hn =>
    intro hc
    rw [(slideNext_eq_self_iff_eq_slideHole hc).mp hn, holeWord_slideHole]
  | move c hn ih =>
    intro hc
    refine (ih (slideNext_mem_slidePath hc)).trans ?_
    rcases T.slideNext_eq_or c with h | h | h
    · exact h ▸ knuthEquiv_holeWord_down hb hc h
    · rw [h, holeWord_right hb hc h]
    · exact absurd h hn

variable (T) in
/-- **A slide preserves the insertion tableau of the Knuth reading word.** -/
@[simp]
theorem robinsonSchensted_knuthReadingWord_slide_fst (hb : inner.IsCorner b) :
    (robinsonSchensted (T.slide hb).knuthReadingWord).1 =
      (robinsonSchensted T.knuthReadingWord).1 :=
  (T.knuthEquiv_knuthReadingWord_slide hb).robinsonSchensted_fst_eq

end TauCeti.SkewSemistandardYoungTableau
