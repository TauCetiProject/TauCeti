/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Move.Exchange
public import TauCeti.KnotTheory.Grid.Move.Unknot

import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Mirror image and orientation reversal of grid links

Following Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Chapters 3 and 7,
`GridLink.mirror` reflects the marking squares in a vertical axis and `GridLink.reverse`
exchanges the two marking types on every component. They are commuting involutions on
grid links, preserving the number of components and fixing the unknot.

The descent follows `GridLink.transpose`. The stabilization proofs adapt
`GridDiagram.isOStabilization_transpose` and `GridDiagram.isXStabilization_transpose`.
A reflected or reversed commutation can exchange two segments with a common endpoint whose
open marking arcs now fail the elementary commutation test. The exchange theorems in
`TauCeti.KnotTheory.Grid.Move.Exchange` supply a sequence of moves in this case.

These operations and their laws concern diagrams modulo grid moves. The comparison with
symmetries of embedded links is separate.
-/

public section

namespace TauCeti

variable {n m : ℕ}

namespace GridDiagram

variable (G : GridDiagram n)

/-! ### Interleaving and commutations -/

/-- Exchanging the markings preserves alternation of column endpoints. -/
@[simp]
theorem columnsInterleaving_swapMarkings (a b : Fin n) :
    G.swapMarkings.ColumnsInterleaving a b ↔ G.ColumnsInterleaving a b := by
  simp only [columnsInterleaving_iff, mem_columnArc, swapMarkings_O, swapMarkings_X]
  tauto

/-- Exchanging the markings preserves alternation of row endpoints. -/
@[simp]
theorem rowsInterleaving_swapMarkings (a b : Fin n) :
    G.swapMarkings.RowsInterleaving a b ↔ G.RowsInterleaving a b := by
  rw [← columnsInterleaving_transpose, swapMarkings_transpose, columnsInterleaving_swapMarkings,
    columnsInterleaving_transpose]

/-- Vertical reflection reverses the labels of the interleaving columns. -/
@[simp]
theorem columnsInterleaving_mirror (a b : Fin n) :
    G.mirror.ColumnsInterleaving a b ↔ G.ColumnsInterleaving a.rev b.rev := by
  simp only [columnsInterleaving_iff, mem_columnArc, mirror_O_apply, mirror_X_apply]

/-- Vertical reflection preserves alternation of row endpoints. -/
@[simp]
theorem rowsInterleaving_mirror (a b : Fin n) :
    G.mirror.RowsInterleaving a b ↔ G.RowsInterleaving a b := by
  simp only [← columnsInterleaving_transpose, mirror_def, relabelColumns_transpose,
    columnsInterleaving_iff, mem_columnArc, relabelRows_O_apply, relabelRows_X_apply,
    Fin.revPerm_apply, Grid.mem_cIoo_rev_rev, or_comm]

/-- Reflection takes a swap of rows to the same swap. -/
@[simp]
theorem swapRows_mirror (a b : Fin n) :
    (G.swapRows a b).mirror = G.mirror.swapRows a b := by
  rw [mirror_def, swapRows, relabelRows_relabelColumns, mirror_def, swapRows]

/-- Reflection takes a swap of columns to the swap of the reversed labels. -/
@[simp]
theorem swapColumns_mirror (a b : Fin n) :
    (G.swapColumns a b).mirror = G.mirror.swapColumns a.rev b.rev := by
  rw [mirror_def, swapColumns_relabelColumns, mirror_def, Fin.revPerm_apply, Fin.revPerm_apply]

variable {G} {H : GridDiagram n}

/-- Exchanging markings takes an elementary commutation to a sequence of grid moves. -/
theorem IsCommutation.movesTo_swapMarkings (h : G.IsCommutation H) :
    G.swapMarkings.MovesTo H.swapMarkings := by
  rcases (isCommutation_iff _ _).mp h with hr | hc
  · obtain ⟨a, -, ha, rfl⟩ := (isRowCommutation_iff _ _).mp hr
    rw [swapRows_swapMarkings]
    apply movesTo_swapRows_of_not_rowsInterleaving
    rw [rowsInterleaving_swapMarkings, rowsInterleaving_iff_not_rowsNoninterleaving]
    exact fun h ↦ h.1 ha
  · obtain ⟨a, -, ha, rfl⟩ := (isColumnCommutation_iff _ _).mp hc
    rw [swapColumns_swapMarkings]
    apply movesTo_swapColumns_of_not_columnsInterleaving
    rw [columnsInterleaving_swapMarkings]
    exact fun h ↦ h.not_columnsNoninterleaving G ha

/-- Vertical reflection takes an elementary commutation to a sequence of grid moves. -/
theorem IsCommutation.movesTo_mirror (h : G.IsCommutation H) :
    G.mirror.MovesTo H.mirror := by
  rcases (isCommutation_iff _ _).mp h with hr | hc
  · obtain ⟨a, -, ha, rfl⟩ := (isRowCommutation_iff _ _).mp hr
    rw [swapRows_mirror]
    apply movesTo_swapRows_of_not_rowsInterleaving
    rw [rowsInterleaving_mirror, rowsInterleaving_iff_not_rowsNoninterleaving]
    exact fun h ↦ h.1 ha
  · obtain ⟨a, -, ha, rfl⟩ := (isColumnCommutation_iff _ _).mp hc
    have hrev : finRotate n (finRotate n a).rev = a.rev := by
      simpa only [Fin.rev_rev] using Fin.finRotate_rev_finRotate_rev a.rev
    rw [swapColumns_mirror, swapColumns, Equiv.swap_comm, ← swapColumns, ← hrev]
    apply movesTo_swapColumns_of_not_columnsInterleaving
    rw [columnsInterleaving_mirror, hrev, Fin.rev_rev, Fin.rev_rev, columnsInterleaving_comm]
    exact fun h ↦ h.not_columnsNoninterleaving G ha

/-! ### Stabilizations -/

/-- Vertical reflection reverses the inserted and split columns of an `X`-stabilization. -/
@[simp]
theorem mirror_stabilizeX (G : GridDiagram n) (c r : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeX c r s).mirror = G.mirror.stabilizeX c.rev r s.rev := by
  ext i
  · induction i using Fin.succAboveCases c.rev with
    | x => simp
    | p i => simp [Fin.rev_succAbove]
  · induction i using Fin.succAboveCases c.rev with
    | x => simp
    | p i => simp [Fin.rev_succAbove, Fin.rev_eq_iff]

/-- Vertical reflection reverses the inserted and split columns of an `O`-stabilization. -/
@[simp]
theorem mirror_stabilizeO (G : GridDiagram n) (c r : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeO c r s).mirror = G.mirror.stabilizeO c.rev r s.rev := by
  rw [← swapMarkings_swapMarkings (G.stabilizeO c r s), stabilizeO_swapMarkings,
    swapMarkings_mirror, mirror_stabilizeX]
  simp

/-- Reflection exchanges the left and right corner types of an `X`-stabilization. -/
@[simp]
theorem isXStabilization_mirror (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    G.mirror.IsXStabilization G'.mirror ↔ G.IsXStabilization G' := by
  have forward {H : GridDiagram n} {H' : GridDiagram (n + 1)}
      (h : H.IsXStabilization H') : H.mirror.IsXStabilization H'.mirror := by
    obtain ⟨c, r, s, hc, hr, rfl⟩ := (isXStabilization_iff _ _).mp h
    rw [mirror_stabilizeX]
    refine H.mirror.isXStabilization_stabilizeX _ _ _ ?_ (by simpa using hr)
    rw [← Fin.rev_succAbove]
    rcases hc with hc | hc
    · right
      rw [← hc]
      simpa only [Fin.rev_rev] using Fin.finRotate_rev_finRotate_rev c.rev
    · left
      have hrev := Fin.finRotate_rev_finRotate_rev (c.succAbove s).rev
      rwa [Fin.rev_rev, hc] at hrev
  exact ⟨fun h ↦ by simpa only [mirror_mirror] using forward h, forward⟩

/-- Reflection exchanges the left and right corner types of an `O`-stabilization. -/
@[simp]
theorem isOStabilization_mirror (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    G.mirror.IsOStabilization G'.mirror ↔ G.IsOStabilization G' := by
  simpa only [swapMarkings_mirror, isXStabilization_swapMarkings] using
    isXStabilization_mirror G.swapMarkings G'.swapMarkings

/-- Reflection preserves and reflects the elementary stabilization relation. -/
@[simp]
theorem isStabilization_mirror (G : GridDiagram n) (G' : GridDiagram (n + 1)) :
    G.mirror.IsStabilization G'.mirror ↔ G.IsStabilization G' := by
  simp only [isStabilization_iff, isOStabilization_mirror, isXStabilization_mirror]

end GridDiagram

namespace GridLink

/-- Reflection in a vertical axis conjugates a cyclic column shift to its inverse. -/
private theorem mirror_cyclicColumns_toGridLink_eq (G : GridDiagram n) :
    G.mirror.toGridLink = (G.relabelColumns (finRotate n)).mirror.toGridLink := by
  have h : (G.relabelColumns (finRotate n)).mirror.relabelColumns (finRotate n) = G.mirror := by
    rw [GridDiagram.mirror_def, GridDiagram.mirror_def,
      GridDiagram.relabelColumns_relabelColumns, GridDiagram.relabelColumns_relabelColumns]
    congr 1
    refine Equiv.ext fun i ↦ ?_
    simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using
      Fin.finRotate_rev_finRotate_rev i.rev
  rw [← h, ← GridDiagram.cyclicColumns_toGridLink_eq]

private theorem mirror_cyclicRows_toGridLink_eq (G : GridDiagram n) :
    G.mirror.toGridLink = (G.relabelRows (finRotate n)).mirror.toGridLink := by
  rw [GridDiagram.mirror_def, GridDiagram.mirror_def, GridDiagram.relabelRows_relabelColumns]
  exact GridDiagram.cyclicRows_toGridLink_eq _

private theorem reverse_cyclicRows_toGridLink_eq (G : GridDiagram n) :
    G.swapMarkings.toGridLink = (G.relabelRows (finRotate n)).swapMarkings.toGridLink := by
  rw [GridDiagram.relabelRows_swapMarkings, ← GridDiagram.cyclicRows_toGridLink_eq]

private theorem reverse_cyclicColumns_toGridLink_eq (G : GridDiagram n) :
    G.swapMarkings.toGridLink = (G.relabelColumns (finRotate n)).swapMarkings.toGridLink := by
  rw [GridDiagram.relabelColumns_swapMarkings, ← GridDiagram.cyclicColumns_toGridLink_eq]

private theorem mirror_commutation_toGridLink_eq {G H : GridDiagram n} (h : G.IsCommutation H) :
    G.mirror.toGridLink = H.mirror.toGridLink :=
  (GridDiagram.toGridLink_eq_iff_movesTo _).mpr h.movesTo_mirror

private theorem reverse_commutation_toGridLink_eq {G H : GridDiagram n} (h : G.IsCommutation H) :
    G.swapMarkings.toGridLink = H.swapMarkings.toGridLink :=
  (GridDiagram.toGridLink_eq_iff_movesTo _).mpr h.movesTo_swapMarkings

private theorem mirror_stabilization_toGridLink_eq {G : GridDiagram n} {H : GridDiagram (n + 1)}
    (h : G.IsStabilization H) : G.mirror.toGridLink = H.mirror.toGridLink :=
  ((GridDiagram.isStabilization_mirror _ _).mpr h).toGridLink_eq

private theorem reverse_stabilization_toGridLink_eq {G : GridDiagram n} {H : GridDiagram (n + 1)}
    (h : G.IsStabilization H) : G.swapMarkings.toGridLink = H.swapMarkings.toGridLink :=
  ((GridDiagram.isStabilization_swapMarkings _ _).mpr h).toGridLink_eq

/-- The mirror image of an oriented grid link, presented by the vertical reflection
of any diagram of the link. -/
def mirror : GridLink → GridLink :=
  lift (fun _ G ↦ G.mirror.toGridLink)
    mirror_cyclicRows_toGridLink_eq mirror_cyclicColumns_toGridLink_eq
    mirror_commutation_toGridLink_eq mirror_stabilization_toGridLink_eq

/-- The orientation reverse of a grid link, exchanging `O` and `X` on every component. -/
def reverse : GridLink → GridLink :=
  lift (fun _ G ↦ G.swapMarkings.toGridLink)
    reverse_cyclicRows_toGridLink_eq reverse_cyclicColumns_toGridLink_eq
    reverse_commutation_toGridLink_eq reverse_stabilization_toGridLink_eq

/-- Reflecting a diagram presents the mirror of its grid link. -/
@[simp]
theorem mirror_toGridLink (G : GridDiagram n) :
    G.toGridLink.mirror = G.mirror.toGridLink :=
  lift_toGridLink _ mirror_cyclicRows_toGridLink_eq mirror_cyclicColumns_toGridLink_eq
    mirror_commutation_toGridLink_eq mirror_stabilization_toGridLink_eq G

/-- Exchanging markings presents the orientation reverse of the grid link. -/
@[simp]
theorem reverse_toGridLink (G : GridDiagram n) :
    G.toGridLink.reverse = G.swapMarkings.toGridLink :=
  lift_toGridLink _ reverse_cyclicRows_toGridLink_eq reverse_cyclicColumns_toGridLink_eq
    reverse_commutation_toGridLink_eq reverse_stabilization_toGridLink_eq G

variable (L : GridLink)

/-- Taking the mirror twice recovers the original link. -/
@[simp]
theorem mirror_mirror : L.mirror.mirror = L := by
  induction L using GridLink.ind with
  | h G => simp

/-- Reversing the orientation twice recovers the original link. -/
@[simp]
theorem reverse_reverse : L.reverse.reverse = L := by
  induction L using GridLink.ind with
  | h G => simp

/-- Mirroring commutes with reversing the orientation of every component. -/
@[simp]
theorem reverse_mirror : L.reverse.mirror = L.mirror.reverse := by
  induction L using GridLink.ind with
  | h G => simp

/-- The mirror image has the same number of components. -/
@[simp]
theorem componentCount_mirror : L.mirror.componentCount = L.componentCount := by
  induction L using GridLink.ind with
  | h G => simp [GridDiagram.componentCount_mirror]

/-- Orientation reversal preserves the number of components. -/
@[simp]
theorem componentCount_reverse : L.reverse.componentCount = L.componentCount := by
  induction L using GridLink.ind with
  | h G => simp [GridDiagram.componentCount_swapMarkings]

/-- A grid link is a knot if and only if its mirror is. -/
@[simp]
theorem isKnot_mirror {L : GridLink} : L.mirror.IsKnot ↔ L.IsKnot := by
  simp only [isKnot_def, componentCount_mirror]

/-- A grid link is a knot if and only if its orientation reverse is. -/
@[simp]
theorem isKnot_reverse {L : GridLink} : L.reverse.IsKnot ↔ L.IsKnot := by
  simp only [isKnot_def, componentCount_reverse]

/-- On the two-column grid, reflection shifts the columns cyclically. -/
@[simp]
theorem mirror_unknot : unknot.mirror = unknot := by
  have h : (Fin.revPerm : Equiv.Perm (Fin 2)) = finRotate 2 := by
    ext i
    fin_cases i <;> decide
  rw [← GridDiagram.toGridLink_twoByTwo, mirror_toGridLink, GridDiagram.mirror_def, h,
    ← GridDiagram.cyclicColumns_toGridLink_eq]

/-- Reversing the unknot gives the unknot. -/
@[simp]
theorem reverse_unknot : unknot.reverse = unknot := by
  have h : GridDiagram.twoByTwo.swapMarkings = GridDiagram.twoByTwo.mirror := by
    ext i <;> simp only [GridDiagram.swapMarkings_O, GridDiagram.swapMarkings_X,
      GridDiagram.mirror_O_apply, GridDiagram.mirror_X_apply] <;> fin_cases i <;> decide
  rw [← GridDiagram.toGridLink_twoByTwo, reverse_toGridLink, h, ← mirror_toGridLink,
    GridDiagram.toGridLink_twoByTwo, mirror_unknot]

/-- Mirroring as an involutive permutation of grid links. -/
def mirrorEquiv : GridLink ≃ GridLink :=
  Function.Involutive.toPerm mirror mirror_mirror

/-- Orientation reversal as an involutive permutation of grid links. -/
def reverseEquiv : GridLink ≃ GridLink :=
  Function.Involutive.toPerm reverse reverse_reverse

/-- The mirror equivalence reflects the link. -/
@[simp]
theorem mirrorEquiv_apply : mirrorEquiv L = L.mirror := (rfl)

/-- The inverse mirror equivalence reflects the link. -/
@[simp]
theorem mirrorEquiv_symm_apply : mirrorEquiv.symm L = L.mirror := (rfl)

/-- The reversal equivalence reverses each component. -/
@[simp]
theorem reverseEquiv_apply : reverseEquiv L = L.reverse := (rfl)

/-- The inverse reversal equivalence reverses each component. -/
@[simp]
theorem reverseEquiv_symm_apply : reverseEquiv.symm L = L.reverse := (rfl)

/-- Two grid links agree exactly when their mirrors agree. -/
@[simp]
theorem mirror_inj {L L' : GridLink} : L.mirror = L'.mirror ↔ L = L' :=
  mirrorEquiv.injective.eq_iff

/-- Two grid links agree exactly when their orientation reverses agree. -/
@[simp]
theorem reverse_inj {L L' : GridLink} : L.reverse = L'.reverse ↔ L = L' :=
  reverseEquiv.injective.eq_iff

end GridLink

namespace GridDiagram

variable {G : GridDiagram n} {H : GridDiagram m}

/-- Reflected diagrams are move-equivalent exactly when the originals are. -/
@[simp]
theorem movesTo_mirror : G.mirror.MovesTo H.mirror ↔ G.MovesTo H := by
  rw [← toGridLink_eq_iff_movesTo, ← toGridLink_eq_iff_movesTo,
    ← GridLink.mirror_toGridLink, ← GridLink.mirror_toGridLink, GridLink.mirror_inj]

/-- Reversing every component preserves and reflects move equivalence. -/
@[simp]
theorem movesTo_swapMarkings : G.swapMarkings.MovesTo H.swapMarkings ↔ G.MovesTo H := by
  rw [← toGridLink_eq_iff_movesTo, ← toGridLink_eq_iff_movesTo,
    ← GridLink.reverse_toGridLink, ← GridLink.reverse_toGridLink, GridLink.reverse_inj]

end GridDiagram

end TauCeti
