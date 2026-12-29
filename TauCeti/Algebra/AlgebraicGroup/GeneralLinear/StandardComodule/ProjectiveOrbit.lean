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

variable {k : Type u} [Field k] [IsAlgClosed k] {N : ℕ} (w : Fin N → k)
  (hw : Module.IsUnimodular k w)

/-- **The projective orbit of any line of `kᴺ` under `GL_N` is the whole projective space.**
Over an algebraically closed field, the inclusion of the orbit scheme of `[w]` into `P(kᴺ)` is
an isomorphism. -/
theorem isIso_projectiveOrbitι :
    IsIso (Comodule.projectiveOrbitι (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _
    (fun v hv ↦ (exists_basePointsRepresentation_eq hw.ne_zero hv).imp fun _ h ↦ by rw [h])

/-- The orbit scheme of every line of `kᴺ` under `GL_N` is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec :
    IsProper (Comodule.projectiveOrbitToSpec (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    (fun v hv ↦ (exists_basePointsRepresentation_eq hw.ne_zero hv).imp fun _ h ↦ by rw [h])

end TauCeti.GeneralLinear
