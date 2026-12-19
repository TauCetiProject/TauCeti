/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# Skew tableaux in one letter

A skew tableau of shape `outer / inner` in the single letter `0` exists exactly when
`outer / inner` is a horizontal strip, that is when `inner` interlaces `outer`
(`TauCeti.BoundedSkewSSYT.nonempty_one_iff`), and it is then unique: every entry is `0`.

Combined with the splitting of the alphabet `TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc` at `e = 1`,
this is the skew form of the branching of tableaux: erasing the largest letter of a skew tableau
of shape `outer / inner` leaves a skew tableau of shape `ν / inner` with `outer / ν` a horizontal
strip.

## Main results

* `TauCeti.BoundedSkewSSYT.nonempty_one_iff`, `TauCeti.BoundedSkewSSYT.card_one`: the skew
  tableaux in one letter are the horizontal strips, each with exactly one filling.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.10.
-/

public section

namespace TauCeti

namespace BoundedSkewSSYT

variable {inner outer : YoungDiagram}

/-- In a single letter every entry of a skew tableau is `0`. -/
@[simp]
theorem val_apply_eq_zero (T : BoundedSkewSSYT 1 inner outer) (i j : ℕ) : T.val i j = 0 := by
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact Nat.lt_one_iff.mp (T.entry_lt hc)
  · exact T.val.zeros_of_notMem_sdiff hc

/-- There is at most one skew tableau of a given shape in a single letter. -/
instance (inner outer : YoungDiagram) : Subsingleton (BoundedSkewSSYT 1 inner outer) :=
  ⟨fun T U => ext fun i j _ => by rw [val_apply_eq_zero, val_apply_eq_zero]⟩

/-- **A skew tableau in one letter is a horizontal strip.** A skew tableau of shape
`outer / inner` in a single letter exists exactly when `inner` interlaces `outer`: column
strictness forbids two skew cells in one column, and conversely the all-zero filling of a
horizontal strip is a tableau. -/
theorem nonempty_one_iff :
    Nonempty (BoundedSkewSSYT 1 inner outer) ↔ YoungDiagram.InterlacedBy outer inner := by
  refine ⟨fun ⟨T⟩ => YoungDiagram.interlacedBy_iff.mpr fun i =>
    ⟨_root_.YoungDiagram.le_rowLen_iff_forall_mem.mpr fun j hj => ?_,
      _root_.YoungDiagram.rowLen_le_of_le T.val.le i⟩, fun h => ⟨⟨{
        entry := fun _ _ => 0
        le := h.le
        row_weak' := fun _ _ _ => le_rfl
        col_strict' := fun hi hn hc => absurd (h.mem_of_lt hi hc) hn
        zeros_inner' := fun _ => rfl
        zeros' := fun _ => rfl }, fun _ _ _ => Nat.zero_lt_one⟩⟩⟩
  -- A skew cell above a cell of `outer` would make the column strictly increase from `0` to `0`.
  by_contra hi
  have hlt := T.val.col_strict (Nat.lt_succ_self i) hi
    (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  rw [val_apply_eq_zero, val_apply_eq_zero] at hlt
  exact lt_irrefl 0 hlt

open scoped Classical in
/-- **Counting skew tableaux in one letter**: there is exactly one when `inner` interlaces
`outer`, and none otherwise. -/
theorem card_one :
    Fintype.card (BoundedSkewSSYT 1 inner outer) =
      if YoungDiagram.InterlacedBy outer inner then 1 else 0 := by
  split_ifs with h
  · obtain ⟨T⟩ := nonempty_one_iff.mpr h
    exact Fintype.card_eq_one_iff.mpr ⟨T, fun _ => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp (nonempty_one_iff.not.mpr h))

end BoundedSkewSSYT

end TauCeti
