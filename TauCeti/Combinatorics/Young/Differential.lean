/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Order.DifferentialPoset.Basic

import TauCeti.Order.ModularLattice.Cover

/-!
# Young's lattice is `1`-differential

Young's lattice, Mathlib's `YoungDiagram` ordered by containment of cells, is the motivating
example of a differential poset: it satisfies Stanley's axioms with parameter `r = 1`.

* (D1) A diagram has finitely many subdiagrams, and the number of cells, the grade of
  `YoungDiagram.instGradeMinOrder`, is a rank function, since a cover adds one cell.
* (D2) The diagrams covering `μ` correspond to the addable cells of `μ` and those covered by `μ` to
  its corners, and there is one more addable cell than there are corners.
* (D3) Young's lattice is distributive, hence modular, and in a modular lattice two distinct
  elements have as many common upper covers as common lower covers.

So every theorem about differential posets applies to Young's lattice, where saturated chains
from the empty diagram are standard Young tableaux.

## Main results

* `TauCeti.isDifferential_youngDiagram`: Young's lattice is `1`-differential.

## References

* R. P. Stanley, *Differential posets*, J. Amer. Math. Soc. 1 (1988), 919–961.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 3.21, Example 3.21.2(2).
* R. P. Stanley, *Algebraic Combinatorics*, 2nd ed., Springer, 2018, Lemma 8.3.
-/

public section

namespace TauCeti

open YoungDiagram

/-- **Young's lattice is `1`-differential**: Mathlib's `YoungDiagram`, ordered by containment of
cells, satisfies Stanley's axioms of a differential poset with parameter `1`. -/
theorem isDifferential_youngDiagram : IsDifferential YoungDiagram 1 where
  pos := one_pos
  finite_Iic := finite_Iic
  graded := ⟨grade ℕ, grade_bot, fun _ _ h ↦ (Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)).symm⟩
  encard_upperCovers μ := by
    simp [encard_upperCovers, encard_lowerCovers, card_addables_eq_card_corners_add_one]
  encard_commonUpperCovers _ _ := encard_commonUpperCovers_eq_encard_commonLowerCovers

end TauCeti
