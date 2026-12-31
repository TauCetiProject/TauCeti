/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# Inward jeu de taquin slides

Let `T` be a semistandard tableau of skew shape `outer / inner` and `b` a corner of `inner`. The
**inward slide** of `T` into `b` starts with a hole at `b` and repeats the following move: of the
entries to the right of the hole and below it, the smaller one moves into the hole, the lower one
when they are equal, and the hole moves to the cell this entry leaves. When only one of the two
cells lies in `outer`, its entry moves; when neither does, the hole is at a corner of `outer` and
the slide stops. The result is a semistandard tableau of shape
`outer.erase h / inner.erase b`, where `h` is the last position of the hole, with the same content.

For example, the slide of the tableau with rows `· 1` and `1 2` into the cell `(0, 0)` has rows
`1 1` and `2`: moving the right one of the two equal entries would leave the rows `1 2` and `1`,
with equal entries in the first column.

An entry that is compared with another has not moved before, so the positions of the hole can be
read off from `T` itself: they are the cells of `T.slidePath b`, in which each cell `c` other than
the last one is followed by `T.slideNext c`. In the slid tableau, each such cell carries the entry
of the next cell of the path, and every cell off the path keeps its entry.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.slideNext`: the cell to which a hole moves.
* `TauCeti.SkewSemistandardYoungTableau.slidePath`: the successive positions of the hole.
* `TauCeti.SkewSemistandardYoungTableau.slideHole`: the last position of the hole.
* `TauCeti.SkewSemistandardYoungTableau.slide`: the inward slide into a corner of the inner diagram.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.isCorner_slideHole`: the hole stops at a corner of the
  outer diagram.
* `TauCeti.SkewSemistandardYoungTableau.slide_apply`: the entries of the slid tableau.
* `TauCeti.SkewSemistandardYoungTableau.bijOn_slide`: the bijection from the cells of the slid
  tableau to the cells of `T` that sends each cell to the one from which its entry comes.
* `TauCeti.SkewSemistandardYoungTableau.content_slide`: a slide preserves the content.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.2, pp. 419--420.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The slide is
  `EnumerativeCombinatorics.jdtSlide`, with last hole `EnumerativeCombinatorics.slideHole`, in
  `EnumerativeCombinatorics/Definitions.lean`. The description of its path is
  `EnumerativeCombinatorics.innerSlideAux_path` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/SlidePath.lean`, and
  `EnumerativeCombinatorics.SkewFilling.IsTableau.jdtSlide` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/SlideTableau.lean` says that a slide of a
  tableau is a tableau with the same set of entries. There the entries are distinct, and the right
  entry moves on ties.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open YoungDiagram

variable {inner outer : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {b c d : ℕ × ℕ}

/-! ### One move of the hole -/

/-- The cell to which a hole at `c` moves in an inward slide: of the cells of `outer` below `c` and
to the right of `c`, the one with the smaller entry, and the one below `c` when the entries are
equal. It is `c` itself when neither cell lies in `outer`. -/
def slideNext (c : ℕ × ℕ) : ℕ × ℕ :=
  if (c.1 + 1, c.2) ∈ outer ∧ ((c.1, c.2 + 1) ∈ outer → T (c.1 + 1) c.2 ≤ T c.1 (c.2 + 1)) then
    (c.1 + 1, c.2)
  else if (c.1, c.2 + 1) ∈ outer then (c.1, c.2 + 1) else c

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.slideNext`. -/
theorem slideNext_def (c : ℕ × ℕ) : T.slideNext c =
    if (c.1 + 1, c.2) ∈ outer ∧ ((c.1, c.2 + 1) ∈ outer → T (c.1 + 1) c.2 ≤ T c.1 (c.2 + 1)) then
      (c.1 + 1, c.2)
    else if (c.1, c.2 + 1) ∈ outer then (c.1, c.2 + 1) else c := (rfl)

/-- The hole moves down exactly when the cell below it lies in `outer` and its entry is at most the
entry to the right of the hole, if there is one. -/
theorem slideNext_eq_below_iff : T.slideNext c = (c.1 + 1, c.2) ↔
    (c.1 + 1, c.2) ∈ outer ∧ ((c.1, c.2 + 1) ∈ outer → T (c.1 + 1) c.2 ≤ T c.1 (c.2 + 1)) := by
  unfold slideNext
  split_ifs <;> simp_all [Prod.ext_iff]

/-- The hole moves to the right exactly when the cell to its right lies in `outer` and its entry is
smaller than the entry below the hole, if there is one. -/
theorem slideNext_eq_right_iff : T.slideNext c = (c.1, c.2 + 1) ↔
    (c.1, c.2 + 1) ∈ outer ∧ ((c.1 + 1, c.2) ∈ outer → T c.1 (c.2 + 1) < T (c.1 + 1) c.2) := by
  unfold slideNext
  split_ifs <;> simp_all [Prod.ext_iff]

/-- The hole stops exactly when neither the cell below it nor the cell to its right lies in
`outer`. -/
theorem slideNext_eq_self_iff :
    T.slideNext c = c ↔ (c.1 + 1, c.2) ∉ outer ∧ (c.1, c.2 + 1) ∉ outer := by
  unfold slideNext
  split_ifs <;> simp_all [Prod.ext_iff]

/-- The hole moves down, moves to the right, or stops. -/
theorem slideNext_eq_or (c : ℕ × ℕ) : T.slideNext c = (c.1 + 1, c.2) ∨
    T.slideNext c = (c.1, c.2 + 1) ∨ T.slideNext c = c := by
  unfold slideNext
  split_ifs <;> simp

/-- A hole that moves goes to the next antidiagonal. -/
theorem slideNext_fst_add_snd (h : T.slideNext c ≠ c) :
    (T.slideNext c).1 + (T.slideNext c).2 = c.1 + c.2 + 1 := by
  rcases T.slideNext_eq_or c with h' | h' | h'
  · simp only [h']; omega
  · simp only [h']; omega
  · exact absurd h' h

/-- The hole moves weakly down and to the right. -/
theorem le_slideNext (c : ℕ × ℕ) : c ≤ T.slideNext c := by
  rcases T.slideNext_eq_or c with h | h | h <;> simp [h, Prod.le_def]

/-- A hole that moves goes to a cell of `outer`. -/
theorem slideNext_mem (h : T.slideNext c ≠ c) : T.slideNext c ∈ outer := by
  rcases T.slideNext_eq_or c with h' | h' | h'
  · exact h' ▸ (T.slideNext_eq_below_iff.mp h').1
  · exact h' ▸ (T.slideNext_eq_right_iff.mp h').1
  · exact absurd h' h

/-- A hole outside `outer` does not move. -/
theorem slideNext_of_notMem (hc : c ∉ outer) : T.slideNext c = c :=
  of_not_not fun h => hc (outer.isLowerSet (T.le_slideNext c) (T.slideNext_mem h))

/-! ### The path of the hole -/

/-- The positions of the hole in an inward slide that starts with a hole at `c`, in order: the hole
moves from each position `d` to `T.slideNext d`, until this is `d` itself. -/
def slidePath (c : ℕ × ℕ) : List (ℕ × ℕ) :=
  if T.slideNext c = c then [c] else c :: slidePath (T.slideNext c)
termination_by outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2)
decreasing_by
  have h := ‹¬ T.slideNext c = c›
  have hc := outer.isLowerSet (T.le_slideNext c) (T.slideNext_mem h)
  have h₁ := lt_colLen_zero_of_mem hc
  have h₂ := snd_lt_of_rowLen_zero_le_of_mem le_rfl hc
  have h₃ := T.slideNext_fst_add_snd h
  omega

/-- A hole that cannot move has a path of one cell. -/
theorem slidePath_of_slideNext_eq (h : T.slideNext c = c) : T.slidePath c = [c] := by
  rw [slidePath, ite_eq_left h]

/-- The path of a hole that moves consists of its position and the path from the next one. -/
theorem slidePath_of_slideNext_ne (h : T.slideNext c ≠ c) :
    T.slidePath c = c :: T.slidePath (T.slideNext c) := by
  rw [slidePath, ite_eq_right h]

/-- Induction along the path of the hole: a property of cells holds everywhere if it holds where the
hole stops and holds at `c` whenever the hole moves from `c` to a cell where it holds. -/
@[elab_as_elim]
theorem slidePath_induction {P : ℕ × ℕ → Prop} (stop : ∀ c, T.slideNext c = c → P c)
    (move : ∀ c, T.slideNext c ≠ c → P (T.slideNext c) → P c) (c : ℕ × ℕ) : P c := by
  induction c using slidePath.induct T with
  | case1 c h => exact stop c h
  | case2 c h ih => exact move c h ih

@[simp]
theorem slidePath_ne_nil (c : ℕ × ℕ) : T.slidePath c ≠ [] := by
  rw [slidePath]
  split_ifs <;> simp

/-- The path starts at the initial position of the hole. -/
@[simp]
theorem head_slidePath (c : ℕ × ℕ) : (T.slidePath c).head (T.slidePath_ne_nil c) = c := by
  by_cases h : T.slideNext c = c
  · simp [T.slidePath_of_slideNext_eq h]
  · simp [T.slidePath_of_slideNext_ne h]

/-- The path contains the initial position of the hole. -/
@[simp]
theorem mem_slidePath_self (c : ℕ × ℕ) : c ∈ T.slidePath c := by
  rw [slidePath]
  split_ifs <;> simp

variable {T}

/-- The path runs weakly down and to the right of its first cell. -/
@[grind →]
theorem le_of_mem_slidePath (h : d ∈ T.slidePath c) : c ≤ d := by
  induction c using T.slidePath_induction with
  | stop c hc => simp_all [slidePath_of_slideNext_eq]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc, List.mem_cons] at h
    exact h.elim (fun h => h.ge) fun h => (T.le_slideNext c).trans (ih h)

/-- The path of a hole in `outer` stays in `outer`. -/
theorem mem_of_mem_slidePath (hc : c ∈ outer) (h : d ∈ T.slidePath c) : d ∈ outer := by
  induction c using T.slidePath_induction with
  | stop c hn => simp_all [slidePath_of_slideNext_eq]
  | move c hn ih =>
    rw [T.slidePath_of_slideNext_ne hn, List.mem_cons] at h
    exact h.elim (fun h => h ▸ hc) (ih (T.slideNext_mem hn))

/-- With each of its cells, the path contains the cell to which the hole moves from there. -/
theorem slideNext_mem_slidePath (h : d ∈ T.slidePath c) : T.slideNext d ∈ T.slidePath c := by
  induction c using T.slidePath_induction with
  | stop c hc => simp_all [slidePath_of_slideNext_eq]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inr (T.mem_slidePath_self _)
    · exact .inr (ih h)

/-- The hole comes to each cell of the path other than the first one by a move from another cell of
the path. -/
theorem eq_or_exists_slideNext_eq_of_mem_slidePath (h : d ∈ T.slidePath c) :
    d = c ∨ ∃ e ∈ T.slidePath c, T.slideNext e ≠ e ∧ T.slideNext e = d := by
  induction c using T.slidePath_induction with
  | stop c hc => simp_all [slidePath_of_slideNext_eq]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc] at h ⊢
    refine (List.mem_cons.mp h).imp_right fun h => ?_
    rcases ih h with rfl | ⟨e, he, hne, hed⟩
    · exact ⟨c, List.mem_cons_self, hc, rfl⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, hne, hed⟩

variable (T)

/-- Each cell of the path other than the last one is followed by the cell to which the hole moves
from there. -/
theorem isChain_slidePath (c : ℕ × ℕ) :
    (T.slidePath c).IsChain fun d e => T.slideNext d = e := by
  induction c using T.slidePath_induction with
  | stop c hc => simp [T.slidePath_of_slideNext_eq hc]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc]
    exact ih.cons_of_ne_nil (T.slidePath_ne_nil _) (T.head_slidePath _).symm

/-- The hole passes through the cells of the path in strictly increasing order. -/
theorem pairwise_lt_slidePath (c : ℕ × ℕ) : (T.slidePath c).Pairwise (· < ·) := by
  induction c using T.slidePath_induction with
  | stop c hc => simp [T.slidePath_of_slideNext_eq hc]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc, List.pairwise_cons]
    exact ⟨fun d hd => ((T.le_slideNext c).lt_of_ne' hc).trans_le (le_of_mem_slidePath hd), ih⟩

variable {T}

/-- The path meets every antidiagonal in at most one cell. -/
theorem eq_of_mem_slidePath_of_add_eq {e : ℕ × ℕ} (hd : d ∈ T.slidePath c)
    (he : e ∈ T.slidePath c) (h : d.1 + d.2 = e.1 + e.2) : d = e := by
  have hnodup : ((T.slidePath c).map fun d => d.1 + d.2).Nodup := by
    refine List.pairwise_map.mpr ((T.pairwise_lt_slidePath c).imp fun hlt => ?_)
    have := Prod.lt_iff.mp hlt
    omega
  exact List.inj_on_of_nodup_map hnodup hd he h

/-- Any two cells of the path are comparable. -/
theorem le_total_of_mem_slidePath {e : ℕ × ℕ} (hd : d ∈ T.slidePath c)
    (he : e ∈ T.slidePath c) : d ≤ e ∨ e ≤ d :=
  List.Pairwise.forall_of_forall_of_flip (R := fun d e => d ≤ e ∨ e ≤ d) (fun _ _ => .inl le_rfl)
    ((T.pairwise_lt_slidePath c).imp fun h => Or.inl h.le)
    ((T.pairwise_lt_slidePath c).imp fun h => Or.inr h.le) hd he

/-- No cell of the path lies strictly below and strictly to the left of another one. -/
theorem notMem_slidePath_of_lt_of_lt (hc : c ∈ T.slidePath b) (h₁ : c.1 < d.1) (h₂ : d.2 < c.2) :
    d ∉ T.slidePath b := by
  intro hd
  rcases le_total_of_mem_slidePath hc hd with h | h
  · exact h.2.not_gt h₂
  · exact h.1.not_gt h₁

/-- When the hole moves down from `c`, its path has no cell to the right of `c` in the row
of `c`. -/
theorem notMem_slidePath_of_slideNext_eq_below (hc : c ∈ T.slidePath b)
    (hn : T.slideNext c = (c.1 + 1, c.2)) {j : ℕ} (hj : c.2 < j) : (c.1, j) ∉ T.slidePath b :=
  fun h => notMem_slidePath_of_lt_of_lt (d := (c.1 + 1, c.2)) h c.1.lt_succ_self hj
    (hn ▸ slideNext_mem_slidePath hc)

/-! ### The last position of the hole -/

variable (T) in
/-- The last position of the hole in an inward slide that starts with a hole at `c`: the cell that
the slide vacates. -/
def slideHole (c : ℕ × ℕ) : ℕ × ℕ := (T.slidePath c).getLast (T.slidePath_ne_nil c)

variable (T) in
/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.slideHole`. -/
theorem slideHole_def (c : ℕ × ℕ) :
    T.slideHole c = (T.slidePath c).getLast (T.slidePath_ne_nil c) := (rfl)

variable (T) in
@[simp]
theorem slideHole_mem_slidePath (c : ℕ × ℕ) : T.slideHole c ∈ T.slidePath c :=
  List.getLast_mem _

variable (T) in
/-- The hole ends weakly below and to the right of its first position. -/
theorem le_slideHole (c : ℕ × ℕ) : c ≤ T.slideHole c :=
  le_of_mem_slidePath (T.slideHole_mem_slidePath c)

variable (T) in
/-- The first move of the hole does not change its last position. -/
@[simp]
theorem slideHole_slideNext (c : ℕ × ℕ) : T.slideHole (T.slideNext c) = T.slideHole c := by
  by_cases hc : T.slideNext c = c
  · rw [hc]
  · simp [slideHole_def, T.slidePath_of_slideNext_ne hc]

variable (T) in
/-- A hole that cannot move stops where it starts. -/
theorem slideHole_of_slideNext_eq (h : T.slideNext c = c) : T.slideHole c = c := by
  simp [slideHole_def, T.slidePath_of_slideNext_eq h]

/-- A hole that starts at a cell of the path stops where the path ends. -/
theorem slideHole_eq_of_mem_slidePath (h : d ∈ T.slidePath c) : T.slideHole d = T.slideHole c := by
  induction c using T.slidePath_induction with
  | stop c hc => simp_all [slidePath_of_slideNext_eq]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc, List.mem_cons] at h
    exact h.elim (fun h => h ▸ rfl) fun h => (ih h).trans (T.slideHole_slideNext c)

/-- The path runs weakly up and to the left of its last cell. -/
@[grind →]
theorem le_slideHole_of_mem_slidePath (h : d ∈ T.slidePath c) : d ≤ T.slideHole c :=
  ((T.pairwise_lt_slidePath c).imp le_of_lt).rel_getLast h

/-- The last position of the hole is the only cell of the path from which it does not move. -/
theorem slideNext_eq_self_iff_eq_slideHole (h : d ∈ T.slidePath c) :
    T.slideNext d = d ↔ d = T.slideHole c := by
  induction c using T.slidePath_induction with
  | stop c hc => simp_all [slideHole_def, slidePath_of_slideNext_eq]
  | move c hc ih =>
    rw [T.slidePath_of_slideNext_ne hc, List.mem_cons] at h
    rw [← T.slideHole_slideNext c]
    rcases h with rfl | h
    · refine iff_of_false hc fun h => hc ?_
      exact le_antisymm ((T.le_slideHole _).trans h.ge) (T.le_slideNext d)
    · exact ih h

variable (T) in
/-- The hole does not move from its last position. -/
@[simp]
theorem slideNext_slideHole (c : ℕ × ℕ) : T.slideNext (T.slideHole c) = T.slideHole c :=
  (slideNext_eq_self_iff_eq_slideHole (T.slideHole_mem_slidePath c)).mpr rfl

variable (T) in
/-- **The hole stops at a corner of the outer diagram.** -/
theorem isCorner_slideHole (hc : c ∈ outer) : outer.IsCorner (T.slideHole c) := by
  obtain ⟨hb, hr⟩ := T.slideNext_eq_self_iff.mp (T.slideNext_slideHole c)
  exact (isCorner_def _ _).mpr
    ⟨mem_of_mem_slidePath hc (T.slideHole_mem_slidePath c), hr, hb⟩

/-- No cell of the outer diagram lies ahead of the last position of the hole. -/
theorem notMem_of_slideHole_lt (h : T.slideHole c < d) : d ∉ outer := fun hd =>
  have hc : c ∈ outer := outer.isLowerSet ((T.le_slideHole c).trans h.le) hd
  (T.isCorner_slideHole hc).notMem_of_lt h hd

/-- The slide vacates no cell of the rows above a cell of the path. -/
theorem rowLen_erase_slideHole_of_lt (hd : d ∈ T.slidePath b) {i : ℕ} (hi : i < d.1) :
    (outer.erase (T.slideHole b)).rowLen i = outer.rowLen i :=
  rowLen_erase_of_lt (hi.trans_le (le_slideHole_of_mem_slidePath hd).1)

variable (T) in
/-- The hole does not move at all exactly when it starts at a corner of the outer diagram. -/
theorem slideHole_eq_self_iff (hc : c ∈ outer) : T.slideHole c = c ↔ outer.IsCorner c := by
  refine ⟨fun h => h ▸ T.isCorner_slideHole hc, fun h => ?_⟩
  exact h.eq_of_le (T.isCorner_slideHole hc).mem (T.le_slideHole c)

/-! ### The slid tableau -/

variable (T) in
/-- The entries of the slid tableau: the last cell of the path is vacated, the other cells of the
path carry the entry of the next cell of the path, and the cells off the path keep their entry. -/
private def slideEntry (b c : ℕ × ℕ) : ℕ :=
  if c = T.slideHole b then 0
  else if c ∈ T.slidePath b then T (T.slideNext c).1 (T.slideNext c).2 else T c.1 c.2

private theorem slideEntry_of_mem (h : c ∈ T.slidePath b) (hc : c ≠ T.slideHole b) :
    T.slideEntry b c = T (T.slideNext c).1 (T.slideNext c).2 := by
  simp [slideEntry, h, hc]

private theorem slideEntry_of_notMem (h : c ∉ T.slidePath b) :
    T.slideEntry b c = T c.1 c.2 := by
  have hc : c ≠ T.slideHole b := fun hc => h (hc ▸ T.slideHole_mem_slidePath b)
  simp [slideEntry, h, hc]

/-- No entry decreases in a slide, except in the cell that is vacated. -/
private theorem le_slideEntry (hc : c ≠ T.slideHole b) : T c.1 c.2 ≤ T.slideEntry b c := by
  by_cases h : c ∈ T.slidePath b
  · rw [slideEntry_of_mem h hc]
    have hle := Prod.le_def.mp (T.le_slideNext c)
    exact T.entry_le_of_le hle.1 hle.2
      (T.slideNext_mem fun h' => hc ((slideNext_eq_self_iff_eq_slideHole h).mp h'))
  · exact (slideEntry_of_notMem h).ge

/-- The slid tableau is weakly increasing along rows. -/
private theorem slideEntry_row_weak {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (h₂ : (i, j₂) ∈ outer)
    (hne : (i, j₂) ≠ T.slideHole b) : T.slideEntry b (i, j₁) ≤ T.slideEntry b (i, j₂) := by
  refine le_trans ?_ (le_slideEntry hne)
  have hright : T i (j₁ + 1) ≤ T i j₂ := T.row_weak_of_le hj h₂
  by_cases h : (i, j₁) ∈ T.slidePath b
  · by_cases hc : (i, j₁) = T.slideHole b
    · simp [slideEntry, hc]
    rw [slideEntry_of_mem h hc]
    rcases T.slideNext_eq_or (i, j₁) with hn | hn | hn
    · have hle := (T.slideNext_eq_below_iff.mp hn).2 (outer.up_left_mem le_rfl hj h₂)
      simpa only [hn] using hle.trans hright
    · simpa only [hn] using hright
    · exact absurd ((slideNext_eq_self_iff_eq_slideHole h).mp hn) hc
  · rw [slideEntry_of_notMem h]
    exact T.row_weak hj h₂

/-- An entry that moves up is smaller than the entry that takes its place. -/
private theorem apply_below_lt_slideEntry (hb : inner.IsCorner b) {i j : ℕ}
    (h : (i, j) ∈ T.slidePath b) (hn : T.slideNext (i, j) = (i + 1, j))
    (hne : (i + 1, j) ≠ T.slideHole b) : T (i + 1) j < T.slideEntry b (i + 1, j) := by
  have hd : (i + 1, j) ∈ T.slidePath b := hn ▸ slideNext_mem_slidePath h
  have hbc := le_of_mem_slidePath h
  have hc := mt (slideNext_eq_self_iff_eq_slideHole hd).mp hne
  have hmem := T.slideNext_mem hc
  rw [slideEntry_of_mem hd hne]
  rcases T.slideNext_eq_or (i + 1, j) with hn' | hn' | hn'
  · simp only [hn'] at hmem ⊢
    refine T.col_strict (Nat.lt_succ_self _) (hb.notMem_of_lt (hbc.trans_lt ?_)) hmem
    exact Prod.mk_lt_mk_iff_left.mpr i.lt_succ_self
  · -- The entry to the right of `(i, j)` lies between the two.
    simp only [hn'] at hmem ⊢
    refine ((T.slideNext_eq_below_iff.mp hn).2 (outer.up_left_mem i.le_succ le_rfl hmem)).trans_lt
      (T.col_strict i.lt_succ_self (hb.notMem_of_lt (hbc.trans_lt ?_)) hmem)
    exact Prod.mk_lt_mk_iff_right.mpr j.lt_succ_self
  · exact absurd hn' hc

/-- The slid tableau is strictly increasing down columns. -/
private theorem slideEntry_col_strict (hb : inner.IsCorner b) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₁ : (i₁, j) ∉ inner.erase b) (h₂ : (i₂, j) ∈ outer) (hne : (i₂, j) ≠ T.slideHole b) :
    T.slideEntry b (i₁, j) < T.slideEntry b (i₂, j) := by
  by_cases h : (i₁, j) ∈ T.slidePath b
  · have hbelow : (i₁ + 1, j) ∈ outer := outer.up_left_mem hi le_rfl h₂
    have hc : T.slideNext (i₁, j) ≠ (i₁, j) := fun h' => (T.slideNext_eq_self_iff.mp h').1 hbelow
    rw [slideEntry_of_mem h (mt (slideNext_eq_self_iff_eq_slideHole h).mpr hc)]
    rcases T.slideNext_eq_or (i₁, j) with hn | hn | hn
    · -- The entry below moves up. If it is the entry of `(i₂, j)`, the hole goes on from there.
      simp only [hn]
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hi'
      · exact apply_below_lt_slideEntry hb h hn hne
      · refine (T.col_strict hi' (hb.notMem_of_lt ?_) h₂).trans_le (le_slideEntry hne)
        exact (le_of_mem_slidePath h).trans_lt (Prod.mk_lt_mk_iff_left.mpr i₁.lt_succ_self)
    · have hlt := (T.slideNext_eq_right_iff.mp hn).2 hbelow
      simp only [hn]
      exact hlt.trans_le ((T.entry_le_of_le hi le_rfl h₂).trans (le_slideEntry hne))
    · exact absurd hn hc
  · have hin : (i₁, j) ∉ inner := fun hin =>
      h₁ (hb.mem_erase_iff.mpr ⟨hin, fun h' => h (h' ▸ T.mem_slidePath_self b)⟩)
    rw [slideEntry_of_notMem h]
    exact (T.col_strict hi hin h₂).trans_le (le_slideEntry hne)

variable (T) in
/-- The **inward slide** of a skew tableau into a corner `b` of its inner diagram. A hole starts at
`b`; the smaller of the entries to its right and below it moves into the hole, the lower one when
they are equal, and leaves the hole in its cell, until there is no such entry. The slid tableau
gains the cell `b` and loses the last position of the hole; these are the same cell when `b` is
also a corner of the outer diagram, and then no entry moves
(`TauCeti.SkewSemistandardYoungTableau.coe_slide_of_isCorner`). -/
def slide (hb : inner.IsCorner b) :
    SkewSemistandardYoungTableau (inner.erase b) (outer.erase (T.slideHole b)) where
  entry i j := T.slideEntry b (i, j)
  le := le_erase_of_notMem ((erase_le _ _).trans T.le) fun h =>
    (mem_erase.mp h).2 (T.le_slideHole b)
  row_weak' hj _ h₂ := by
    obtain ⟨h₂, hne⟩ := (T.isCorner_slideHole (T.le hb.mem)).mem_erase_iff.mp h₂
    exact slideEntry_row_weak hj h₂ hne
  col_strict' hi h₁ h₂ := by
    obtain ⟨h₂, hne⟩ := (T.isCorner_slideHole (T.le hb.mem)).mem_erase_iff.mp h₂
    exact slideEntry_col_strict hb hi h₁ h₂ hne
  zeros_inner' h := by
    obtain ⟨h, hbc⟩ := mem_erase.mp h
    rw [slideEntry_of_notMem (mt le_of_mem_slidePath hbc), T.zeros_of_mem_inner h]
  zeros' {i j} h := by
    have hb' := T.le hb.mem
    by_cases hc : (i, j) = T.slideHole b
    · simp [slideEntry, hc]
    have h' : (i, j) ∉ outer := fun h' => h ((T.isCorner_slideHole hb').mem_erase_iff.mpr ⟨h', hc⟩)
    rw [slideEntry_of_notMem (mt (mem_of_mem_slidePath hb') h'), T.zeros h']

variable (T) in
/-- **The entries of the slid tableau.** The last position of the hole is vacated, the other cells
of the path of the hole carry the entry of the next cell of the path, and the cells off the path
keep their entry. -/
@[grind =]
theorem slide_apply (hb : inner.IsCorner b) (i j : ℕ) :
    T.slide hb i j = if (i, j) = T.slideHole b then 0
      else if (i, j) ∈ T.slidePath b then T (T.slideNext (i, j)).1 (T.slideNext (i, j)).2
      else T i j := (rfl)

/-- A cell of the path of the hole, other than the last one, receives the entry of the next cell of
the path. -/
theorem slide_apply_of_mem (hb : inner.IsCorner b) {i j : ℕ} (h : (i, j) ∈ T.slidePath b)
    (hne : (i, j) ≠ T.slideHole b) :
    T.slide hb i j = T (T.slideNext (i, j)).1 (T.slideNext (i, j)).2 :=
  slideEntry_of_mem h hne

/-- A cell of the path from which the hole moves receives the entry of the cell to which the hole
moves. -/
theorem slide_apply_of_slideNext_ne (hb : inner.IsCorner b) (h : c ∈ T.slidePath b)
    (hc : T.slideNext c ≠ c) :
    T.slide hb c.1 c.2 = T (T.slideNext c).1 (T.slideNext c).2 :=
  slide_apply_of_mem hb h (mt (slideNext_eq_self_iff_eq_slideHole h).mpr hc)

/-- A cell off the path of the hole keeps its entry. -/
theorem slide_apply_of_notMem (hb : inner.IsCorner b) {i j : ℕ} (h : (i, j) ∉ T.slidePath b) :
    T.slide hb i j = T i j :=
  slideEntry_of_notMem h

/-- No entry decreases in a slide, except in the cell that is vacated. -/
theorem le_slide_apply (hb : inner.IsCorner b) {i j : ℕ} (h : (i, j) ≠ T.slideHole b) :
    T i j ≤ T.slide hb i j :=
  le_slideEntry h

/-- An entry of the slid tableau is less than every entry of the original tableau that lies further
down in its column and off the path of the hole. -/
theorem slide_apply_lt_of_notMem_slidePath (hb : inner.IsCorner b) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₁ : (i₁, j) ∉ inner.erase b) (h₂ : (i₂, j) ∈ outer) (h : (i₂, j) ∉ T.slidePath b) :
    T.slide hb i₁ j < T i₂ j := by
  rw [← slide_apply_of_notMem hb h]
  refine (T.slide hb).col_strict hi h₁ ?_
  refine (T.isCorner_slideHole (T.le hb.mem)).mem_erase_iff.mpr ⟨h₂, fun h' => h ?_⟩
  exact h' ▸ T.slideHole_mem_slidePath b

variable (T) in
/-- A slide into a corner of both diagrams moves no entry: it only removes the corner from both. -/
theorem coe_slide_of_isCorner (hb : inner.IsCorner b) (hb' : outer.IsCorner b) :
    ⇑(T.slide hb) = ⇑T := by
  have hhole := (T.slideHole_eq_self_iff hb'.mem).mpr hb'
  have hpath := T.slidePath_of_slideNext_eq
    (T.slideNext_eq_self_iff.mpr ⟨hb'.below_notMem, hb'.right_notMem⟩)
  ext i j
  by_cases h : (i, j) = b
  · rw [slide_apply, hhole, ite_eq_left h, T.zeros_of_mem_inner (h ▸ hb.mem)]
  · exact slide_apply_of_notMem hb (by simpa [hpath] using h)

private theorem ne_slideHole_of_mem_sdiff
    (hc : c ∈ (outer.erase (T.slideHole b)).cells \ (inner.erase b).cells) : c ≠ T.slideHole b :=
  fun h => notMem_erase (h ▸ (Finset.mem_sdiff.mp hc).1)

variable (T) in
/-- Sending each cell of the slid tableau to the cell from which its entry comes is a bijection onto
the cells of the tableau. -/
theorem bijOn_slide (hb : inner.IsCorner b) :
    Set.BijOn (fun c => if c ∈ T.slidePath b then T.slideNext c else c)
      ((outer.erase (T.slideHole b)).cells \ (inner.erase b).cells : Finset (ℕ × ℕ))
      (outer.cells \ inner.cells : Finset (ℕ × ℕ)) := by
  have hh := T.isCorner_slideHole (T.le hb.mem)
  have hmaps : Set.MapsTo (fun c => if c ∈ T.slidePath b then T.slideNext c else c)
      ((outer.erase (T.slideHole b)).cells \ (inner.erase b).cells : Finset (ℕ × ℕ))
      (outer.cells \ inner.cells : Finset (ℕ × ℕ)) := by
    intro c hc
    simp only [Finset.coe_sdiff, Set.mem_sdiff, SetLike.mem_coe, mem_cells, hh.mem_erase_iff,
      hb.mem_erase_iff] at hc ⊢
    obtain ⟨⟨hco, hch⟩, hci⟩ := hc
    split_ifs with h
    · have hn := mt (slideNext_eq_self_iff_eq_slideHole h).mp hch
      exact ⟨T.slideNext_mem hn, hb.notMem_of_lt <|
        (le_of_mem_slidePath h).trans_lt ((T.le_slideNext c).lt_of_ne' hn)⟩
    · exact ⟨hco, fun hc => hci ⟨hc, fun hcb => h (hcb ▸ T.mem_slidePath_self b)⟩⟩
  have hinj : Set.InjOn (fun c => if c ∈ T.slidePath b then T.slideNext c else c)
      ((outer.erase (T.slideHole b)).cells \ (inner.erase b).cells : Finset (ℕ × ℕ)) := by
    intro c hc d hd hcd
    dsimp only at hcd
    split_ifs at hcd with h h' h'
    · have h₁ := T.slideNext_fst_add_snd <|
        mt (slideNext_eq_self_iff_eq_slideHole h).mp (ne_slideHole_of_mem_sdiff hc)
      have h₂ := T.slideNext_fst_add_snd <|
        mt (slideNext_eq_self_iff_eq_slideHole h').mp (ne_slideHole_of_mem_sdiff hd)
      rw [hcd] at h₁
      exact eq_of_mem_slidePath_of_add_eq h h' (by omega)
    · exact absurd (hcd ▸ slideNext_mem_slidePath h) h'
    · exact absurd (hcd ▸ slideNext_mem_slidePath h') h
    · exact hcd
  refine ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj ?_⟩
  have h₁ := hb.card_erase
  have h₂ := hh.card_erase
  rw [card_cells_sdiff T.le, card_cells_sdiff (T.slide hb).le]
  omega

variable (T) in
/-- **A slide preserves the content.** -/
@[simp]
theorem content_slide (hb : inner.IsCorner b) : (T.slide hb).content = T.content := by
  have hbij := T.bijOn_slide hb
  ext k
  simp only [content_apply, Finset.card_filter]
  refine Finset.sum_nbij _ hbij.mapsTo hbij.injOn hbij.surjOn fun c hc => ?_
  by_cases h : c ∈ T.slidePath b
  · rw [slide_apply_of_mem hb h (ne_slideHole_of_mem_sdiff hc), ite_eq_left h]
  · rw [slide_apply_of_notMem hb h, ite_eq_right h]

end TauCeti.SkewSemistandardYoungTableau
