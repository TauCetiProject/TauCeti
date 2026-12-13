/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Perfect
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

/-!
# Perfectness of the presentation of `J₃`

The exact carrier `TauCeti.SporadicName.J3.Group`, presented by the transcribed presentation
`TauCeti.Sporadic.j3Presentation` of the third Janko group on its standard generators `a` and `b`,
is perfect, already from the three relations `a² = b³ = (ab)¹⁹ = 1`, whose exponents are pairwise
coprime (`TauCeti.GroupPresentation.isPerfect_of_coprime`): a homomorphism to a commutative group
sends `a` to an element `x` with `x² = 1` and `b` to an element `y` with `y³ = 1`, and
`(xy)¹⁹ = 1` then gives `x¹⁹ = y⁻¹⁹`, an element whose order divides both `2` and `3`, so
`x¹⁹ = y¹⁹ = 1`; then `x = 1` and `y = 1`, because `19` is prime to `2` and to `3`.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model.

## Main results

* `TauCeti.Sporadic.isPerfect_group_J3`: the exact carrier attached to the name `J3` is perfect.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, presentation `J3G1-P1`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/J3G1-P1>.
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name `J3`, presented by the eight relators of
`j3Presentation`, is perfect. -/
instance isPerfect_group_J3 : Group.IsPerfect SporadicName.J3.Group :=
  (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_J3).mpr <|
    -- The relators `a²`, `b³` and `(ab)¹⁹` are the first, second and fourth of the transcribed
    -- list.
    j3Presentation.isPerfect_of_coprime j3Presentation_generatorCount (a := 2) (b := 3)
      (c := 19) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)

end TauCeti.Sporadic
