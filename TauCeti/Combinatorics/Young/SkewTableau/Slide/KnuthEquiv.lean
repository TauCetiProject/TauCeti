/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.KnuthReadingWord
public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Basic

/-!
# Slides preserve the Knuth class of the reading word

An inward slide of a semistandard skew tableau changes its Knuth reading word to a Knuth equivalent
one (`TauCeti.SkewSemistandardYoungTableau.knuthEquiv_knuthReadingWord_slide`). So the slide does
not change the insertion tableau of the reading word
(`TauCeti.SkewSemistandardYoungTableau.robinsonSchensted_knuthReadingWord_slide_fst`), and by
iteration neither does any sequence of slides. More generally, jeu de taquin equivalent tableaux
have Knuth equivalent reading words (`TauCeti.SkewSemistandardYoungTableau.JdtEquiv.knuthEquiv`).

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
  `EnumerativeCombinatorics.knuthEquiv_readingWord_slide_down`. The statement for jeu de taquin
  equivalent tableaux is `EnumerativeCombinatorics.knuthEquiv_readingWord_of_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/Rectify.lean`. There the entries are distinct;
  here they may be repeated.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List YoungDiagram Relation

variable {inner outer : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {b c : ℕ × ℕ}

/-! ### The words during a slide -/

/-- A slide does not change the entries of a row in columns where its path does not meet the
row. -/
private theorem rowSegment_slide (hb : inner.IsCorner b) {i m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → (i, j) ∉ T.slidePath b) :
    (T.slide hb).rowSegment i m n = T.rowSegment i m n := by
  rw [rowSegment_def, rowSegment_def, map_inj_left]
  exact fun j hj => slide_apply_of_notMem hb (h j (Ico.mem.mp hj).1 (Ico.mem.mp hj).2)

/-- A slide does not change the word of a row that its path does not meet. -/
private theorem rowKnuthReadingWord_slide (hb : inner.IsCorner b) {i : ℕ}
    (hi : ∀ j, (i, j) ∉ T.slidePath b) :
    (T.slide hb).rowKnuthReadingWord i = T.rowKnuthReadingWord i := by
  have h₁ : b.1 ≠ i := fun h => hi b.2 (h ▸ T.mem_slidePath_self b)
  have h₂ : (T.slideHole b).1 ≠ i := by
    rintro rfl
    exact hi _ (T.slideHole_mem_slidePath b)
  rw [rowKnuthReadingWord_def, hb.rowLen_erase, (T.isCorner_slideHole (T.le hb.mem)).rowLen_erase,
    ite_eq_right h₁, ite_eq_right h₂, rowKnuthReadingWord_def]
  exact T.rowSegment_slide hb fun j _ _ => hi j

/-- The reading word when the hole is at the cell `c` of its path: the rows below `c` are those of
`T`, the rows above `c` are those of the slid tableau, and in the row of `c` the entries to the left
of `c` are those of the slid tableau and the entries to the right of `c` those of `T`. -/
private def holeWord (hb : inner.IsCorner b) (c : ℕ × ℕ) : List ℕ :=
  (Ico (c.1 + 1) (outer.colLen 0)).reverse.flatMap T.rowKnuthReadingWord ++
    ((T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
      T.rowSegment c.1 (c.2 + 1) (outer.rowLen c.1)) ++
    (range c.1).reverse.flatMap (T.slide hb).rowKnuthReadingWord

/-- At the start of the slide the word is that of `T`. -/
private theorem holeWord_self (hb : inner.IsCorner b) : T.holeWord hb b = T.knuthReadingWord := by
  rw [T.knuthReadingWord_eq_append b.1 le_rfl, holeWord, rowLen_erase_self hb.mem, rowSegment_self,
    nil_append, rowKnuthReadingWord_def, hb.rowLen_eq_snd_add_one]
  congr 1
  refine flatMap_congr fun i hi => T.rowKnuthReadingWord_slide hb fun j hj => ?_
  have h₁ := (Prod.le_def.mp (le_of_mem_slidePath hj)).1
  have h₂ := mem_range.mp (mem_reverse.mp hi)
  exact h₁.not_gt h₂

/-- At the end of the slide the word is that of the slid tableau. -/
private theorem holeWord_slideHole (hb : inner.IsCorner b) :
    T.holeWord hb (T.slideHole b) = (T.slide hb).knuthReadingWord := by
  have hh := T.isCorner_slideHole (T.le hb.mem)
  rw [(T.slide hb).knuthReadingWord_eq_append _ (colLen_le_of_le (erase_le _ _) 0), holeWord,
    rowKnuthReadingWord_def, rowLen_erase_self hh.mem, hh.rowLen_eq_snd_add_one, rowSegment_self,
    append_nil]
  congr 2
  refine flatMap_congr fun i hi => (T.rowKnuthReadingWord_slide hb fun j hj => ?_).symm
  have h₁ := (Prod.le_def.mp (le_slideHole_of_mem_slidePath hj)).1
  have h₂ := (Ico.mem.mp (mem_reverse.mp hi)).1
  exact h₁.not_gt h₂

variable {T}

/-- A move of the hole to the right does not change the word. -/
private theorem holeWord_right (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1, c.2 + 1)) : T.holeWord hb (c.1, c.2 + 1) = T.holeWord hb c := by
  have hlt := mem_iff_lt_rowLen.mp (T.slideNext_eq_right_iff.mp hn).1
  have hS : T.slide hb c.1 c.2 = T c.1 (c.2 + 1) := by
    simpa [hn] using slide_apply_of_slideNext_ne hb hc (by simp [hn, Prod.ext_iff])
  have hs := rowLen_erase_le_snd (μ := inner) (le_of_mem_slidePath hc)
  rw [holeWord, holeWord, rowSegment_eq_append_cons _ hs c.2.lt_succ_self,
    rowSegment_self, T.rowSegment_eq_append_cons le_rfl hlt, rowSegment_self, hS]
  simp

/-- When the hole moves down from `c`, the row of `c` in the slid tableau has the entry from below
`c` in the column of `c`, and the entries of `T` to the right of it. -/
private theorem rowSegment_slide_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) {n : ℕ} (h : c.2 < n) :
    (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) n =
      (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
        T (c.1 + 1) c.2 :: T.rowSegment c.1 (c.2 + 1) n := by
  have hk : T.slide hb c.1 c.2 = T (c.1 + 1) c.2 := by
    simpa [hn] using slide_apply_of_slideNext_ne hb hc (by simp [hn, Prod.ext_iff])
  rw [rowSegment_eq_append_cons _ (rowLen_erase_le_snd (le_of_mem_slidePath hc)) h, hk,
    T.rowSegment_slide hb fun l hl _ => notMem_slidePath_of_slideNext_eq_below hc hn hl]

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
  have hd' : (c.1 + 1, c.2) ∈ T.slidePath b := hn ▸ slideNext_mem_slidePath hc
  have hj := mem_iff_lt_rowLen.mp hd
  have hlower := T.sortedLE_rowSegment (i := c.1 + 1) (m := (inner.erase b).rowLen c.1) le_rfl
  have hupper := (T.slide hb).sortedLE_rowSegment (i := c.1) (m := (inner.erase b).rowLen c.1)
    ((outer.rowLen_anti c.1 (c.1 + 1) c.1.le_succ).trans
      (rowLen_erase_slideHole_of_lt hd' c.1.lt_succ_self).ge)
  rw [T.rowSegment_eq_append_cons (rowLen_erase_le_snd (le_of_mem_slidePath hc)) hj] at hlower ⊢
  rw [rowSegment_slide_down hb hc hn hj] at hupper ⊢
  refine knuthEquiv_two_row_exchange hlower hupper
    (((T.slide hb).forall₂_rowSegment_iff T).mpr fun l hl hlc => ?_)
    ((T.forall₂_rowSegment_iff T).mpr fun l hl hle => T.col_strict c.1.lt_succ_self ?_
      (mem_iff_lt_rowLen.mpr hle))
  · exact slide_apply_lt_of_notMem_slidePath hb c.1.lt_succ_self
      (fun h => hl.not_gt (mem_iff_lt_rowLen.mp h)) (outer.up_left_mem le_rfl hlc.le hd)
      (notMem_slidePath_of_lt_of_lt hc c.1.lt_succ_self hlc)
  · exact hb.notMem_of_lt ((le_of_mem_slidePath hc).trans_lt (Prod.mk_lt_mk_iff_right.mpr hl))

/-- When the hole moves down from `c`, the words of the row below `c` and the row of `c`, read in
this order, change to Knuth equivalent ones. -/
private theorem knuthEquiv_rows_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    KnuthEquiv
      ((T.slide hb).rowSegment (c.1 + 1) ((inner.erase b).rowLen (c.1 + 1)) c.2 ++
        T.rowSegment (c.1 + 1) (c.2 + 1) (outer.rowLen (c.1 + 1)) ++
          (T.slide hb).rowKnuthReadingWord c.1)
      (T.rowKnuthReadingWord (c.1 + 1) ++
        ((T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) c.2 ++
          T.rowSegment c.1 (c.2 + 1) (outer.rowLen c.1))) := by
  have hd' : (c.1 + 1, c.2) ∈ T.slidePath b := hn ▸ slideNext_mem_slidePath hc
  have hj := mem_iff_lt_rowLen.mp (T.slideNext_eq_below_iff.mp hn).1
  have hs := rowLen_erase_le_snd (μ := inner) (le_of_mem_slidePath hc)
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
  have hlower : T.rowKnuthReadingWord (c.1 + 1) =
      T.rowSegment (c.1 + 1) ((inner.erase b).rowLen (c.1 + 1)) ((inner.erase b).rowLen c.1) ++
        T.rowSegment (c.1 + 1) ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1)) := by
    rw [rowKnuthReadingWord_def, hin, T.rowSegment_append hs' (hs.trans hj.le)]
  have hupper : (T.slide hb).rowKnuthReadingWord c.1 =
      (T.slide hb).rowSegment c.1 ((inner.erase b).rowLen c.1) (outer.rowLen (c.1 + 1)) ++
        T.rowSegment c.1 (outer.rowLen (c.1 + 1)) (outer.rowLen c.1) := by
    rw [rowKnuthReadingWord_def, rowLen_erase_slideHole_of_lt hd' c.1.lt_succ_self,
      ← rowSegment_append _ (hs.trans hj.le) he,
      T.rowSegment_slide hb fun l hl _ =>
        notMem_slidePath_of_slideNext_eq_below hc hn (hj.trans_le hl)]
  rw [hlower, hupper,
    T.rowSegment_slide hb fun l _ hl => notMem_slidePath_of_lt_of_lt hc c.1.lt_succ_self hl,
    ← T.rowSegment_append hs' hs, ← T.rowSegment_append (Nat.succ_le_of_lt hj) he]
  simpa using h

/-- A move of the hole down gives a Knuth equivalent word. -/
private theorem knuthEquiv_holeWord_down (hb : inner.IsCorner b) (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) :
    KnuthEquiv (T.holeWord hb (c.1 + 1, c.2)) (T.holeWord hb c) := by
  have hlt : c.1 + 1 < outer.colLen 0 :=
    lt_colLen_zero_of_mem (T.slideNext_eq_below_iff.mp hn).1
  have h := ((knuthEquiv_rows_down hb hc hn).append_left
    ((Ico (c.1 + 1 + 1) (outer.colLen 0)).reverse.flatMap T.rowKnuthReadingWord)).append_right
    ((range c.1).reverse.flatMap (T.slide hb).rowKnuthReadingWord)
  rw [holeWord, holeWord, range_succ, Ico.eq_cons hlt]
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

/-- Jeu de taquin equivalent tableaux have Knuth equivalent reading words. -/
theorem JdtEquiv.knuthEquiv
    {S T : Σ inner outer, SkewSemistandardYoungTableau inner outer} (h : JdtEquiv S T) :
    KnuthEquiv S.2.2.knuthReadingWord T.2.2.knuthReadingWord := by
  refine eqvGen_le (r' := InvImage KnuthEquiv
    fun S : Σ inner outer, SkewSemistandardYoungTableau inner outer => S.2.2.knuthReadingWord)
    (fun S T h => ?_) _ _ (jdtEquiv_iff_eqvGen.mp h)
  obtain ⟨T, hb⟩ := h
  exact (T.knuthEquiv_knuthReadingWord_slide hb).symm

end TauCeti.SkewSemistandardYoungTableau
