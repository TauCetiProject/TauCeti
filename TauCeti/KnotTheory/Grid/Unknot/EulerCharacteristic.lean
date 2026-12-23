/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Series.EulerCharacteristic
public import TauCeti.KnotTheory.Grid.Move.Unknot
import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Invariance
import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Series

/-!
# The Euler characteristics of the grid homologies of the unknot

On every grid diagram of the unknot, the Alexander-graded Euler characteristic of simply blocked
grid homology `G-hat` is `1`
(`TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_one`): such a grid is
connected by grid moves to the standard `2 × 2` grid
(`TauCeti.GridDiagram.movesTo_twoByTwo_of_toGridLink_eq_unknot`), on which `G-hat` is
one-dimensional in bidegree `(0, 0)`, and the Euler characteristic of `G-hat` is a grid-move
invariant. The graded Euler characteristic of fully blocked grid homology `GH~` of an unknot grid
of size `n` is therefore `(1 - t⁻¹) ^ (n - 1)`, with `t = T ^ 2`
(`TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot`): `1 - t⁻¹` on
a `2 × 2` grid and `(1 - t⁻¹) ^ 2` on a `3 × 3` one. So the Euler characteristic of `GH~` depends
on the size of the grid, and only that of `G-hat` is an invariant of the knot.

## Main results

* `TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_eq_one`: `χ(G-hat) = 1` on
  every unknot grid.
* `TauCeti.GridDiagram.IsKnot.gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot`:
  `χ(GH~) = (1 - t⁻¹) ^ (n - 1)` on every unknot grid of size `n`.

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Section 4.7 (the Euler
characteristics of `G-hat` and of `GH~`).
-/

public section

open LaurentPolynomial

namespace TauCeti.GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

/-- **`χ(G-hat) = 1` for the unknot.** On every grid diagram of the unknot, over any field of
characteristic two and for any blocked column `i`, the Alexander-graded Euler characteristic of
simply blocked grid homology is `1`. -/
theorem gradedSimplyBlockedHomologyEulerChar_eq_one (K : Type*) [Field K] [CharP K 2]
    (h : G.toGridLink = GridLink.unknot) (i : Fin n) :
    hG.gradedSimplyBlockedHomologyEulerChar K i = 1 := by
  rw [hG.gradedSimplyBlockedHomologyEulerChar_eq_of_movesTo i 0 K
    (movesTo_twoByTwo_of_toGridLink_eq_unknot h)]
  exact gradedSimplyBlockedHomologyEulerChar_twoByTwo K

/-- **`χ(GH~) = (1 - t⁻¹) ^ (n - 1)` for the unknot.** On every grid diagram of the unknot of size
`n`, the graded Euler characteristic of fully blocked grid homology, in the square root `T` of the
Alexander variable, is `(1 - T⁻²) ^ (n - 1)`. -/
theorem gradedHomologyEulerChar_eq_of_toGridLink_eq_unknot (h : G.toGridLink = GridLink.unknot) :
    hG.toOddComponentGridDiagram.gradedHomologyEulerChar = (1 - T (-2)) ^ (n - 1) := by
  rw [hG.gradedHomologyEulerChar_eq ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩,
    hG.gradedSimplyBlockedHomologyEulerChar_eq_one (ZMod 2) h, map_one, mul_one]

end TauCeti.GridDiagram.IsKnot
