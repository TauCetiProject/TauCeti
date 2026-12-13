/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Transitive

/-!
# Projective orbits of the standard representation of `GL_N`

Over a field `k`, the rational points of `GL_N` act transitively on the lines of the standard
representation `kᴺ`. Over an algebraically closed field the projective orbit scheme of every line
`[w]` is therefore the whole projective space `P(kᴺ)`, and in particular it is proper over `k`.

The special-linear counterpart for `SL₂` is
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine`; the results here follow it,
with `GL_N` in arbitrary rank in place of `SL₂`.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `exists_span_basePointsRepresentation_eq`: the rational points of `GL_N` carry every line of
  `kᴺ` onto every other.
* `isIso_projectiveOrbitι`, `isProper_projectiveOrbitToSpec`: the orbit scheme of every line of
  `kᴺ` is all of `P(kᴺ)`, hence proper.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 7.19.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear

universe u

attribute [local instance] standardComodule

/-- **`GL_N` acts transitively on the lines of `kᴺ`.** For nonzero vectors `w` and `v` of `kᴺ`,
some rational point of `GL_N` carries the line `k ∙ w` onto the line `k ∙ v`. -/
theorem exists_span_basePointsRepresentation_eq {k : Type u} [Field k] {N : ℕ} {w : Fin N → k}
    (hw : w ≠ 0) (v : Fin N → k) (hv : v ≠ 0) :
    ∃ g : WithConv (coordinateHopfAlgebra k N →ₐ[k] k),
      k ∙ Comodule.basePointsRepresentation (Fin N → k) g w = k ∙ v := by
  obtain ⟨g, hg⟩ := exists_basePointsRepresentation_eq hw hv
  exact ⟨g, by rw [hg]⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {N : ℕ} (w : Fin N → k) (hw : IsUnimodular k w)

omit [IsAlgClosed k] in
include hw in
/-- A unimodular vector of `kᴺ` is nonzero. -/
private theorem ne_zero_of_isUnimodular : w ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf⟩ := isUnimodular_iff.mp hw
  simp at hf

/-- **The projective orbit of any line of `kᴺ` under `GL_N` is the whole projective space.**
Over an algebraically closed field, the inclusion of the orbit scheme of `[w]` into `P(kᴺ)` is
an isomorphism. -/
theorem isIso_projectiveOrbitι :
    IsIso (Comodule.projectiveOrbitι (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_eq (ne_zero_of_isUnimodular w hw))

/-- The orbit scheme of every line of `kᴺ` under `GL_N` is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec :
    IsProper (Comodule.projectiveOrbitToSpec (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_eq (ne_zero_of_isUnimodular w hw))

end TauCeti.GeneralLinear
