/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Perfect
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

/-!
# Perfectness of the presentation of `Fi₂₂`

The exact carrier `TauCeti.SporadicName.Fi22.Group`, presented by the transcribed presentation
`TauCeti.Sporadic.fi22Presentation` of the Fischer group `Fi₂₂` on its standard generators `a` and
`b`, is perfect, already from the first three relations `a² = b¹³ = (ab)¹¹ = 1`, whose exponents
are pairwise coprime (`TauCeti.GroupPresentation.isPerfect_of_coprime`): a homomorphism to a
commutative group sends `a` to an element `x` with `x² = 1` and `b` to an element `y` with
`y¹³ = 1`, and `(xy)¹¹ = 1` then gives `x¹¹ = y⁻¹¹`, an element whose order divides both `2` and
`13`, so `x¹¹ = y¹¹ = 1`; then `x = 1` and `y = 1`, because `11` is prime to `2` and to `13`.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model. It is that of `TauCeti.Sporadic.isPerfect_group_McL`, whose presentation has
power relations of the same shape.

## Main results

* `TauCeti.Sporadic.isPerfect_group_Fi22`: the exact carrier attached to the name `Fi22` is
  perfect.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, presentation `F22G1-P1`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/F22G1-P1>.
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name `Fi22`, presented by the thirteen relators of
`fi22Presentation`, is perfect. -/
instance isPerfect_group_Fi22 : Group.IsPerfect SporadicName.Fi22.Group :=
  (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_Fi22).mpr <|
    -- The relators `a²`, `b¹³` and `(ab)¹¹` are the first three of the transcribed list.
    fi22Presentation.isPerfect_of_coprime fi22Presentation_generatorCount (a := 2) (b := 13)
      (c := 11) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)

end TauCeti.Sporadic
