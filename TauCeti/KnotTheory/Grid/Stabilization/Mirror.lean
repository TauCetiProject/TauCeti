/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Mirror
public import TauCeti.KnotTheory.Grid.Stabilization.Basic

import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Vertical reflection of grid stabilizations

Reflecting a stabilization reverses the inserted and split column labels and keeps the new
row fixed. This lets the mirror operation descend to grid links modulo moves.

The stabilization conventions follow Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 3. The proofs adapt `GridDiagram.isOStabilization_transpose` and
`GridDiagram.isXStabilization_transpose` to vertical reflection.
-/

public section

namespace TauCeti.GridDiagram

variable {n : ℕ}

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

/-- Vertical reflection preserves and reflects elementary `X`-stabilizations. -/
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

/-- Vertical reflection preserves and reflects elementary `O`-stabilizations. -/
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

/-- Vertical reflection preserves and reflects elementary destabilizations. -/
@[simp]
theorem isDestabilization_mirror (G' : GridDiagram (n + 1)) (G : GridDiagram n) :
    G'.mirror.IsDestabilization G.mirror ↔ G'.IsDestabilization G := by
  simp only [isDestabilization_iff_isStabilization, isStabilization_mirror]

end TauCeti.GridDiagram
