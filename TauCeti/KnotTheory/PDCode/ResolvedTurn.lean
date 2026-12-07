/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Basic

/-!
# The half-edge matching for a single smoothed crossing

At a chosen crossing, `resolvedTurn` pairs the four slots by the A- or B-smoothing. At every
other crossing it pairs opposite slots. This permutation acts on the original half-edges:
following it alternately with the edge pairing traces the components that pass through an
original half-edge.
Mirroring the diagram exchanges the two choices of smoothing.

## References

* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395–407
  (the A- and B-smoothings).
-/

public section

namespace TauCeti.PDCode

open Equiv

variable {n : ℕ} (D : PDCode n) (c : Fin n) (t : Bool)

/-- The turn on the four slots at crossing `j` when `c` alone is smoothed. -/
def resolvedSlotTurn (j : Fin n) : Perm (Fin 4) :=
  if j = c then slotSmoothing (bif t then D.overPair c else !D.overPair c)
  else oppositeCrossingSlot

/-- At the selected crossing the slot turn is the chosen smoothing. -/
@[simp] theorem resolvedSlotTurn_self :
    D.resolvedSlotTurn c t c = slotSmoothing (bif t then D.overPair c else !D.overPair c) := by
  simp [resolvedSlotTurn]

/-- At any other crossing the slot turn pairs opposite slots. -/
@[simp] theorem resolvedSlotTurn_of_ne {j : Fin n} (hj : j ≠ c) :
    D.resolvedSlotTurn c t j = oppositeCrossingSlot := by
  simp [resolvedSlotTurn, hj]

/-- Both the smoothing at `c` and the opposite turn elsewhere pair the four slots. -/
theorem isPerfectMatching_resolvedSlotTurn (j : Fin n) :
    IsPerfectMatching (D.resolvedSlotTurn c t j) := by
  by_cases hj : j = c <;> simp [hj]

/-- Smooth the single crossing `c` of `D` by its `A`-smoothing (`t = true`) or `B`-smoothing
(`t = false`), while passing straight to the opposite slot at
every other crossing. -/
def resolvedTurn : Perm (Fin (4 * n)) :=
  D.halfEdge.permCongr
    ((crossingSlotEquiv n).permCongr (Equiv.prodCongrRight (D.resolvedSlotTurn c t)))

/-- The defining equation of `TauCeti.PDCode.resolvedTurn`. -/
theorem resolvedTurn_def :
    D.resolvedTurn c t = D.halfEdge.permCongr
      ((crossingSlotEquiv n).permCongr (Equiv.prodCongrRight (D.resolvedSlotTurn c t))) := (rfl)

/-- At the smoothed crossing `c`, `resolvedTurn` reconnects slots by the chosen local smoothing. -/
@[simp] theorem resolvedTurn_crossing_self (k : Fin 4) :
    D.resolvedTurn c t (D.halfEdge (crossingSlotEquiv n (c, k))) =
      D.crossing c (slotSmoothing (bif t then D.overPair c else !D.overPair c) k) := by
  simp [resolvedTurn_def]

/-- Away from `c`, `resolvedTurn` moves to the opposite slot just as `crossingTurn` does. -/
@[simp] theorem resolvedTurn_crossing_of_ne {j : Fin n} (hj : j ≠ c) (k : Fin 4) :
    D.resolvedTurn c t (D.halfEdge (crossingSlotEquiv n (j, k))) =
      D.crossing j (oppositeCrossingSlot k) := by
  simp [resolvedTurn_def, hj]

/-- The turn permutation is a perfect matching of the half-edge labels. -/
theorem isPerfectMatching_resolvedTurn : IsPerfectMatching (D.resolvedTurn c t) := by
  rw [resolvedTurn_def]
  exact PerfectMatching.isPerfectMatching_permCongr _ (PerfectMatching.isPerfectMatching_permCongr _
    (PerfectMatching.isPerfectMatching_prodCongrRight (D.isPerfectMatching_resolvedSlotTurn c t)))

/-- Applying the turn at a single resolved crossing twice returns every half-edge. -/
@[simp] theorem resolvedTurn_apply_apply (h : Fin (4 * n)) :
    D.resolvedTurn c t (D.resolvedTurn c t h) = h :=
  (D.isPerfectMatching_resolvedTurn c t).apply_apply h

/-- Mirroring exchanges the two smoothings of `resolvedTurn`. -/
@[simp] theorem resolvedTurn_mirror : D.mirror.resolvedTurn c t = D.resolvedTurn c !t := by
  rw [resolvedTurn_def, resolvedTurn_def, mirror_halfEdge]
  congr 3
  funext j
  by_cases hj : j = c
  · subst j
    cases t <;> simp
  · simp [hj]

end TauCeti.PDCode
