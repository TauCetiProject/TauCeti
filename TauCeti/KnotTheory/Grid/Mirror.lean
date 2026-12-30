/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import TauCeti.KnotTheory.Grid.Diagram.Basic

import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The mirror image of a grid diagram

Reflecting a planar grid diagram in a vertical axis keeps vertical segments vertical, so they
still cross over the horizontal ones, while it reverses the orientation of the plane. The
reflected diagram therefore presents the mirror image of the link, with the same orientation
(Ozsváth--Stipsicz--Szabó, Section 7.1). This file defines the reflection on grid diagrams and
the matching reflection on grid states.

On the torus the reflection is `t ↦ -t` in the column direction. It moves the column of squares
whose left edge is the column line `c` to the column of squares named `c.rev`, so on the
lower-left names of marking squares it acts by `Fin.rev` (`GridDiagram.mirror`). It moves the
column line `c` to the column line `-c` modulo `n`, written `finRotate n c.rev`, so on grid
states it negates the column (`GridState.mirror`). The two maps are different, just as for the
half-turn `GridDiagram.rotate` and `GridState.halfTurn`; it is the pair of them that is the
reflection of the torus, carrying rectangles and the markings they cover along together.

## Main definitions

* `TauCeti.GridState.mirror`: the reflection of a grid state in a vertical axis, negating the
  column of every occupied grid point modulo `n`.
* `TauCeti.GridDiagram.mirror`: the reflection of a grid diagram in a vertical axis, reversing
  the column names of the marking squares.

## Main results

* `TauCeti.GridState.mirror_mirror`, `TauCeti.GridDiagram.mirror_mirror`: both reflections are
  involutions.
* `TauCeti.GridState.mem_pointSet_mirror`, `TauCeti.GridDiagram.mem_OSet_mirror`,
  `TauCeti.GridDiagram.mem_XSet_mirror`: the point set of a reflected state and the marking sets
  of a reflected diagram.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1.
-/

public section

namespace TauCeti

variable {n : ℕ}

namespace GridState

/-- The reflection of a grid state in a vertical axis of the torus: the point in column `c`
moves to column `-c` modulo `n`, written `finRotate n c.rev`, and keeps its row.

This is the reflection of grid points that matches the reflection `GridDiagram.mirror` of the
marking squares. -/
def mirror (x : GridState n) : GridState n :=
  x.relabelColumns (Fin.revPerm.trans (finRotate n))

/-- The reflection of a grid state is the relabeling of its columns by negation modulo `n`. -/
theorem mirror_def (x : GridState n) :
    x.mirror = x.relabelColumns (Fin.revPerm.trans (finRotate n)) :=
  (rfl)

/-- The reflected state occupies, in column `-c`, the row that the original state occupies in
column `c`. -/
theorem mirror_apply_finRotate_rev (x : GridState n) (c : Fin n) :
    x.mirror (finRotate n c.rev) = x c := by
  rw [mirror_def, relabelColumns_apply]
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.trans_apply, Fin.revPerm_apply]

/-- The reflected state, read off a column: the row it occupies in column `c` is the row the
original state occupies in column `-c`. -/
theorem mirror_apply (x : GridState n) (c : Fin n) :
    x.mirror c = x (finRotate n c.rev) := by
  conv_lhs => rw [← Fin.finRotate_rev_finRotate_rev c]
  rw [mirror_apply_finRotate_rev]

/-- The reflection of grid states is an involution. -/
@[simp]
theorem mirror_mirror (x : GridState n) : x.mirror.mirror = x := by
  ext c
  rw [mirror_apply, mirror_apply, Fin.finRotate_rev_finRotate_rev]

/-- The reflection of grid states is involutive. -/
theorem mirror_involutive : Function.Involutive (mirror (n := n)) :=
  mirror_mirror

/-- A grid point lies in the reflected state exactly when its reflection, which negates the
column, lies in the original state. -/
theorem mem_pointSet_mirror (x : GridState n) (p : Fin n × Fin n) :
    p ∈ x.mirror.pointSet ↔ (finRotate n p.1.rev, p.2) ∈ x.pointSet := by
  rw [mem_pointSet, mem_pointSet, mirror_apply]

end GridState

namespace GridDiagram

variable (G : GridDiagram n)

/-- The reflection of a grid diagram in a vertical axis of the torus. The marking square named
by its lower-left corner `(c, r)` moves to the square named `(c.rev, r)`. The reflected diagram
presents the mirror image of the link that `G` presents. -/
def mirror (G : GridDiagram n) : GridDiagram n :=
  G.relabelColumns Fin.revPerm

/-- The reflection of a grid diagram is the relabeling of its columns by the reversal
`Fin.revPerm`. -/
theorem mirror_def : G.mirror = G.relabelColumns Fin.revPerm :=
  (rfl)

/-- The `O`-marking of the reflected diagram in column `c` sits in the row of the `O`-marking of
the original diagram in column `c.rev`. -/
@[simp]
theorem mirror_O_apply (c : Fin n) : G.mirror.O c = G.O c.rev :=
  (rfl)

/-- The `X`-marking of the reflected diagram in column `c` sits in the row of the `X`-marking of
the original diagram in column `c.rev`. -/
@[simp]
theorem mirror_X_apply (c : Fin n) : G.mirror.X c = G.X c.rev :=
  (rfl)

/-- A square carries an `O`-marking of the reflected diagram exactly when its reflection carries
an `O`-marking of the original diagram. -/
theorem mem_OSet_mirror (p : Fin n × Fin n) : p ∈ G.mirror.OSet ↔ (p.1.rev, p.2) ∈ G.OSet := by
  rw [mem_OSet, mem_OSet, mirror_O_apply]

/-- A square carries an `X`-marking of the reflected diagram exactly when its reflection carries
an `X`-marking of the original diagram. -/
theorem mem_XSet_mirror (p : Fin n × Fin n) : p ∈ G.mirror.XSet ↔ (p.1.rev, p.2) ∈ G.XSet := by
  rw [mem_XSet, mem_XSet, mirror_X_apply]

/-- The reflection of grid diagrams is an involution. -/
@[simp]
theorem mirror_mirror : G.mirror.mirror = G := by
  ext c <;> simp

/-- The reflection of grid diagrams is involutive. -/
theorem mirror_involutive : Function.Involutive (mirror (n := n)) :=
  mirror_mirror

/-- Exchanging the two marking states commutes with the reflection. -/
@[simp]
theorem swapMarkings_mirror : G.swapMarkings.mirror = G.mirror.swapMarkings := by
  ext c <;> simp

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

end GridDiagram

end TauCeti
