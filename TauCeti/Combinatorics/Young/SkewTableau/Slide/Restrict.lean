/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Basic

/-!
# Slides of restricted skew tableaux

Jeu de taquin slides commute with the restriction of a skew tableau to an interval of letters. Let
`T` be a semistandard skew tableau and `b` a corner of its inner diagram. In the inward slide of `T`
into `b` the hole first passes the entries below `k`, then those in `[k, l)` and then the others.
Its position between the first two stages is
`TauCeti.SkewSemistandardYoungTableau.slideHoleBelow`. The restriction to the letters in `[k, l)` of
the slid tableau is itself an inward slide of the restriction of `T`, into this cell
(`TauCeti.SkewSemistandardYoungTableau.restrict_slide`). When no entry in `[k, l)` moves, the cell
is a corner of both diagrams of the restriction, and its slide only removes this corner from both.

The split shape of the slid tableau at `k` is the split shape of `T` at `k` without the same cell
(`TauCeti.SkewSemistandardYoungTableau.splitShape_slide`). This describes how a slide changes the
chain of diagrams of a skew tableau.

For example, let `T` have the rows `· 1` and `0 2`. The slide into `(0, 0)` moves `0` up and then
`2` to the left, with result `0 1 / 2`. The restriction of `T` to `[1, 3)` has the rows
`· 1` and `· 2`, and its slide into `(1, 0)` has the rows `· 1` and `2`: it is the restriction of
`0 1 / 2` to `[1, 3)`.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.slideHoleBelow`: the position of the hole of a slide when it
  has passed the entries below a cutoff.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.slidePath_restrict`: the path of a hole in a restriction.
* `TauCeti.SkewSemistandardYoungTableau.splitShape_slide`: the split shapes of a slid tableau.
* `TauCeti.SkewSemistandardYoungTableau.restrict_slide`: a slide restricts to a slide.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.2, p. 428.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0.
  `TauCeti.SkewSemistandardYoungTableau.restrict_slide` corresponds to
  `EnumerativeCombinatorics.restrictEntries_jdtSlide_of_isInnerBox` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/RestrictEntries.lean`, whose plan is followed:
  the path of the slide of the restriction is a segment of the path of the slide. There the entries
  are distinct, and the restriction is either unchanged or a slide.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open YoungDiagram

variable {inner outer μ ν : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {b c d : ℕ × ℕ} {k l : ℕ}

/-! ### The path of the hole in a restriction -/

/-- When no cell of the split shape `μ` at `k` lies ahead of a hole, the hole moves in the
restriction to the letters in `[k, l)` as it does in the tableau, but stops before it leaves the
split shape `ν` at `l`. -/
theorem slideNext_restrict (hkl : k ≤ l) (hμ : T.splitShape k = μ) (hν : T.splitShape l = ν)
    (hc : ∀ d, c < d → d ∉ μ) :
    (T.restrict hkl hμ hν).slideNext c = if T.slideNext c ∈ ν then T.slideNext c else c := by
  have hb := hc (c.1 + 1, c.2) (Prod.mk_lt_mk_iff_left.mpr c.1.lt_succ_self)
  have hr := hc (c.1, c.2 + 1) (Prod.mk_lt_mk_iff_right.mpr c.2.lt_succ_self)
  subst hμ hν
  rw [slideNext_def, slideNext_def]
  grind [mem_splitShape]

/-- When no cell of the split shape `μ` at `k` lies ahead of a hole, its path in the restriction to
the letters in `[k, l)` is the part of its path in the tableau that lies in the split shape `ν` at
`l`. -/
theorem slidePath_restrict (hkl : k ≤ l) (hμ : T.splitShape k = μ) (hν : T.splitShape l = ν)
    (hc : ∀ d, c < d → d ∉ μ) (hcν : c ∈ ν) :
    (T.restrict hkl hμ hν).slidePath c = (T.slidePath c).filter (· ∈ ν) := by
  induction c using T.slidePath_induction with
  | stop c h =>
    have h' : (T.restrict hkl hμ hν).slideNext c = c := by
      simp [T.slideNext_restrict hkl hμ hν hc, h]
    simp [slidePath_of_slideNext_eq _ h, slidePath_of_slideNext_eq _ h', hcν]
  | move c h ih =>
    have hnext := T.slideNext_restrict hkl hμ hν hc
    rw [T.slidePath_of_slideNext_ne h, List.filter_cons_of_pos (by simpa using hcν)]
    by_cases hn : T.slideNext c ∈ ν
    · rw [ite_eq_left hn] at hnext
      rw [slidePath_of_slideNext_ne _ (hnext ▸ h), hnext,
        ih (fun d hd => hc d ((T.le_slideNext c).trans_lt hd)) hn]
    · rw [ite_eq_right hn] at hnext
      rw [slidePath_of_slideNext_eq _ hnext, List.filter_eq_nil_iff.mpr fun d hd => ?_]
      simpa using fun hd' => hn (ν.isLowerSet (le_of_mem_slidePath hd) hd')

/-- In the restriction to the letters below `l`, the hole of a slide passes through the cells of its
path that lie in the split shape at `l`. -/
private theorem mem_slidePath_restrict_zero (hb : inner.IsCorner b) :
    d ∈ (T.restrict l.zero_le T.splitShape_zero rfl).slidePath b ↔
      d ∈ T.slidePath b ∧ d ∈ T.splitShape l := by
  rw [T.slidePath_restrict _ _ _ (fun _ => hb.notMem_of_lt) (T.le_splitShape l hb.mem),
    List.mem_filter, decide_eq_true_iff]

/-! ### The hole among the entries below a cutoff -/

/-- The position of the hole in an inward slide into `b` when it has passed the entries below `k`:
the cell where it stops when only these entries move. -/
def slideHoleBelow (k : ℕ) (b : ℕ × ℕ) : ℕ × ℕ :=
  (T.restrict k.zero_le T.splitShape_zero rfl).slideHole b

/-- `TauCeti.SkewSemistandardYoungTableau.slideHoleBelow` is the last position of the hole in the
restriction to the letters below `k`. -/
theorem slideHoleBelow_def (hν : T.splitShape k = ν) (b : ℕ × ℕ) :
    T.slideHoleBelow k b = (T.restrict k.zero_le T.splitShape_zero hν).slideHole b := by
  subst hν
  rfl

/-- The hole passes through its position below each cutoff. -/
theorem slideHoleBelow_mem_slidePath (hb : inner.IsCorner b) (k : ℕ) :
    T.slideHoleBelow k b ∈ T.slidePath b :=
  ((T.mem_slidePath_restrict_zero hb).mp (slideHole_mem_slidePath _ _)).1

/-- When the hole has passed the entries below `k`, it is at a corner of the split shape at `k`. -/
theorem isCorner_slideHoleBelow (hb : b ∈ T.splitShape k) :
    (T.splitShape k).IsCorner (T.slideHoleBelow k b) :=
  isCorner_slideHole _ hb

/-- No entry is below `0`, so the hole is still at its first position. -/
@[simp]
theorem slideHoleBelow_zero (hb : inner.IsCorner b) : T.slideHoleBelow 0 b = b := by
  rw [T.slideHoleBelow_def T.splitShape_zero, slideHole_eq_self_iff _ hb.mem]
  exact hb

/-- When all entries are below `k`, the hole is at its last position. -/
theorem slideHoleBelow_eq_slideHole (hk : T.splitShape k = outer) (b : ℕ × ℕ) :
    T.slideHoleBelow k b = T.slideHole b := by
  rw [T.slideHoleBelow_def hk, restrict_eq_self]

/-- **The hole passes the letters of consecutive intervals in turn**: from its position when it has
passed the entries below `k`, it goes on through the entries in `[k, l)` to its position when it has
passed those below `l`. -/
@[simp]
theorem slideHole_restrict (hb : inner.IsCorner b) (hkl : k ≤ l) (hμ : T.splitShape k = μ)
    (hν : T.splitShape l = ν) :
    (T.restrict hkl hμ hν).slideHole (T.slideHoleBelow k b) = T.slideHoleBelow l b := by
  subst hμ hν
  have hcorner := T.isCorner_slideHoleBelow (T.le_splitShape k hb.mem)
  have hpath := T.slideHoleBelow_mem_slidePath hb k
  have hmem := T.monotone_splitShape hkl hcorner.mem
  have h₁ := T.slidePath_restrict hkl rfl rfl (fun _ => hcorner.notMem_of_lt) hmem
  have h₂ := T.slidePath_restrict l.zero_le T.splitShape_zero rfl
    (fun _ hd => hb.notMem_of_lt ((le_of_mem_slidePath hpath).trans_lt hd)) hmem
  rw [T.slideHoleBelow_def (k := l) rfl b,
    ← slideHole_eq_of_mem_slidePath ((T.mem_slidePath_restrict_zero hb).mpr ⟨hpath, hmem⟩)]
  simp only [slideHole_def, h₁, h₂]

/-- In a restriction, the hole that starts at its position below `k` is below each cutoff where it
is in the tableau, with the cutoff moved into the interval. -/
@[simp]
theorem slideHoleBelow_restrict (hb : inner.IsCorner b) (hkl : k ≤ l) (hμ : T.splitShape k = μ)
    (hν : T.splitShape l = ν) (m : ℕ) :
    (T.restrict hkl hμ hν).slideHoleBelow m (T.slideHoleBelow k b) =
      T.slideHoleBelow (max k (min l m)) b := by
  rw [slideHoleBelow_def _ (T.splitShape_restrict hkl hμ hν m),
    T.restrict_restrict hkl hμ hν _ _ _ (le_max_left k (min l m)) hμ rfl,
    T.slideHole_restrict hb]

/-! ### Slides of restrictions -/

/-- **The split shapes of a slid tableau**: the split shape at `k` loses the cell where the hole is
when it has passed the entries below `k`. -/
@[simp]
theorem splitShape_slide (hb : inner.IsCorner b) (k : ℕ) :
    (T.slide hb).splitShape k = (T.splitShape k).erase (T.slideHoleBelow k b) := by
  have hcorner := T.isCorner_slideHoleBelow (T.le_splitShape k hb.mem)
  have hhole := T.isCorner_slideHole (T.le hb.mem)
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, hcorner.mem_erase_iff, mem_splitShape, hhole.mem_erase_iff,
    hb.mem_erase_iff]
  by_cases hc : (i, j) ∈ T.slidePath b
  · by_cases hH : (i, j) = T.slideHole b
    · -- The vacated cell: if its entry is below `k`, all moving entries are.
      refine iff_of_false (fun h => h.1.2 hH) fun ⟨hc', hne⟩ => hne (le_antisymm ?_ ?_)
      · exact le_slideHole_of_mem_slidePath ((T.mem_slidePath_restrict_zero hb).mpr ⟨hc, hc'⟩)
      · exact hH ▸ le_slideHole_of_mem_slidePath (T.slideHoleBelow_mem_slidePath hb k)
    · -- The cell receives the entry of the next cell of the path.
      have hn := mt (slideNext_eq_self_iff_eq_slideHole hc).mp hH
      have hlt : b < T.slideNext (i, j) :=
        (le_of_mem_slidePath hc).trans_lt ((T.le_slideNext _).lt_of_ne' hn)
      have hbc : (i, j) ∈ inner → (i, j) = b := fun h => hb.eq_of_le h (le_of_mem_slidePath hc)
      have hnext : T.slideNext (i, j) ∈ T.splitShape k ↔
          T (T.slideNext (i, j)).1 (T.slideNext (i, j)).2 < k :=
        mem_splitShape_of_mem_sdiff (by simp [T.slideNext_mem hn, hb.notMem_of_lt hlt])
      have hrestr := T.slideNext_restrict k.zero_le T.splitShape_zero rfl fun d hd =>
        hb.notMem_of_lt ((le_of_mem_slidePath hc).trans_lt hd)
      have hstop (h : (i, j) ∈ T.splitShape k) := slideNext_eq_self_iff_eq_slideHole
        ((T.mem_slidePath_restrict_zero hb).mpr ⟨hc, h⟩)
      rw [← T.slideHoleBelow_def rfl b] at hstop
      have hdown : T.slideNext (i, j) ∈ T.splitShape k → (i, j) ∈ T.splitShape k :=
        (T.splitShape k).isLowerSet (T.le_slideNext _)
      rw [T.slide_apply_of_mem hb hc hH, ← hnext]
      have hout := mem_of_mem_slidePath (T.le hb.mem) hc
      grind
  · rw [slide_apply_of_notMem hb hc, mem_splitShape]
    have h₁ : (i, j) ≠ b := fun h => hc (h ▸ T.mem_slidePath_self b)
    have h₂ : (i, j) ≠ T.slideHole b := fun h => hc (h ▸ T.slideHole_mem_slidePath b)
    have h₃ : (i, j) ≠ T.slideHoleBelow k b := fun h => hc (h ▸ T.slideHoleBelow_mem_slidePath hb k)
    simp [h₁, h₂, h₃]

/-- **A slide restricts to a slide.** The restriction to the letters in `[k, l)` of the slide of `T`
into `b` is the slide of the restriction of `T` into the cell where the hole is when it has passed
the entries below `k`. When none of the entries that move lies in `[k, l)`, this slide moves nothing
(`TauCeti.SkewSemistandardYoungTableau.coe_slide_of_isCorner`). -/
theorem restrict_slide (hb : inner.IsCorner b) (hkl : k ≤ l) (hμ : T.splitShape k = μ)
    (hν : T.splitShape l = ν) :
    (T.slide hb).restrict hkl (hμ ▸ T.splitShape_slide hb k)
        (by rw [T.slideHole_restrict hb, T.splitShape_slide hb, hν]) =
      (T.restrict hkl hμ hν).slide
        (hμ ▸ T.isCorner_slideHoleBelow (T.le_splitShape k hb.mem)) :=
  splitShape_injective <| funext fun m => by
    simp only [splitShape_restrict, splitShape_slide, T.slideHoleBelow_restrict hb]

end TauCeti.SkewSemistandardYoungTableau
