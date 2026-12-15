/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Perfect
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

/-!
# Perfectness of the presentation of `Suz`

The exact carrier `TauCeti.SporadicName.Suz.Group`, presented by the transcribed presentation
`TauCeti.Sporadic.suzPresentation` of the sporadic Suzuki group on seven involutions `a`, …, `g`,
is perfect. This is read off the relators: a homomorphism to a commutative group sends every
generator to an element of order at most `2`, so it kills `a = (cd)⁴`; then `(ab)⁵`, `(bc)³`,
`(bf)³` and `(gb)³` kill `b`, `c`, `f` and `g`; then `((bcdcd)⁵e)³` kills `e`, and `(de)³` kills
`d`. In the form of `TauCeti.GroupPresentation.isPerfect_of_expSum`: integer combinations of the
exponent-sum vectors of the relators give the seven unit vectors.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model.

## Main results

* `TauCeti.Sporadic.isPerfect_group_Suz`: the exact carrier attached to the name `Suz` is perfect.

## References

* R. Lindenbergh, *Group Presentations Library*, version 1.0, record `GPLTable.Suz.1`,
  <https://doris.tudelft.nl/~rlindenbergh/GPL/gpl.g>, for the presentation.
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name `Suz`, presented by the thirty-four relators
of `suzPresentation`, is perfect. -/
instance isPerfect_group_Suz : Group.IsPerfect SporadicName.Suz.Group := by
  refine (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_Suz).mpr (suzPresentation.isPerfect_of_expSum ?_)
  have h7 (i : Fin suzPresentation.generatorCount) : i.val < 7 :=
    i.isLt.trans_eq suzPresentation_generatorCount
  /- Row `i` holds the coefficients that combine the relators into the unit vector of the
  generator of index `i`. The relators are numbered from zero: `0`–`6` are the squares `a²`, …,
  `g²`, `7` is `(ab)⁵`, `8` is `(bc)³`, `10` is `(de)³`, `11` is `(bf)³`, `13` is `(gb)³`, `28` is
  `a⁻¹(cd)⁴` and `32` is `((bcdcd)⁵e)³`, with exponent-sum vectors `2a`, …, `2g`, `5a + 5b`,
  `3b + 3c`, `3d + 3e`, `3b + 3f`, `3b + 3g`, `-a + 4c + 4d` and `15b + 30c + 30d + 3e`. -/
  let coefficients : List (List ℤ) :=
    [[0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     [-2, -2, -2, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     [2, 1, 1, 2, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     [-30, -30, -15, -16, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       15, 0, 0, 0, -1],
     [30, 30, 15, 15, -1, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       -15, 0, 0, 0, 1],
     [2, 1, 2, 2, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     [2, 1, 2, 2, 0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]
  refine fun i ↦ ⟨coefficients.getD i [], fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hi' := h7 ⟨i, hi⟩
  have hj' := h7 ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [coefficients]

end TauCeti.Sporadic
