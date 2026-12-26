/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.Dissection.Count
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Prod

/-!
# Worked checks for dissections of a convex polygon

The regions of a dissection of the hexagon, the dissections of the square, and the first values of
the count of dissections.
-/

open Finset

namespace TauCeti.Polygon

/-- The diagonals `(0, 2)` and `(0, 4)` dissect the hexagon into two triangles and a
quadrilateral. The numbers of sides are `3 + 4 + 3 = 6 + 2 * 2`. -/
example :
    IsDissection 6 {(0, 2), (0, 4)} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 5) = {0, 4, 5} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 4) = {0, 2, 3, 4} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 2) = {0, 1, 2} := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> ext v <;> simp only [mem_regionVertices] <;> decide +revert

/-- This dissection of the hexagon is not a triangulation, since one of its regions has four
sides. -/
example : ¬IsTriangulation 6 {(0, 2), (0, 4)} := by
  decide

/-- The two diagonals of the square cross, so together they do not form a dissection. -/
example : ¬IsDissection 4 {(0, 2), (1, 3)} := by
  decide

/-- The three dissections of the square: the empty one and one for each diagonal. -/
example : IsDissection 4 ∅ ∧ IsDissection 4 {(0, 2)} ∧ IsDissection 4 {(1, 3)} := by
  decide

/-- The triangle, the square, the pentagon and the hexagon have `1`, `3`, `11` and `45`
dissections. -/
example :
    Nat.card {D // IsDissection 3 D} = 1 ∧ Nat.card {D // IsDissection 4 D} = 3 ∧
      Nat.card {D // IsDissection 5 D} = 11 ∧ Nat.card {D // IsDissection 6 D} = 45 := by
  refine ⟨(card_dissections 1).trans ?_, (card_dissections 2).trans ?_,
    (card_dissections 3).trans ?_, (card_dissections 4).trans ?_⟩ <;>
  simp [Nat.smallSchroder_succ_eq_largeSchroder_div_two, Nat.largeSchroder_succ,
    ← Nat.range_succ_eq_Iic, sum_range_succ]

end TauCeti.Polygon
