/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The translations of the function field of `y² = x³ - x`

The translations of an elliptic curve by its rational points act faithfully on its function field
`F`, and form a normal subgroup of `Aut(F / k)` of finite index, a copy of the degree-zero divisor
class group `Cl⁰(F)` (Stichtenoth, Exercise 6.14). Whether this subgroup is finite depends on the
constant field, as the curve `y² = x³ - x` shows.

Over `𝔽₃` the curve has four points (`TauCeti.WorkedExamples.pointCount_curveX3SubX`): the point at
infinity and `(0, 0)`, `(1, 0)` and `(2, 0)`. So the translations of its function field `F` over
`𝔽₃` form a group of order `4`, and its class number `h = #Cl⁰(F)` is `4`. Over a separably closed
field of characteristic other than two, for instance an algebraic closure of `𝔽₃`, the curve has
infinitely many points, and the translations form an infinite group.

## Main results

* `TauCeti.CurveX3SubX.natCard_point_zmod_three`: the curve has four points over `𝔽₃`, counted in
  Mathlib's point type.
* `TauCeti.CurveX3SubX.natCard_range_translationHom_zmod_three`: the translations of its function
  field over `𝔽₃` form a group of order `4`.
* `TauCeti.CurveX3SubX.classNumber_zmod_three`: its class number over `𝔽₃` is `4`.
* `TauCeti.CurveX3SubX.infinite_range_translationHom`: over a separably closed field of
  characteristic other than two, the translations form an infinite group.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Exercise 6.14.
-/

public section

open WeierstrassCurve

namespace TauCeti.CurveX3SubX

/-- **`y² = x³ - x` has four points over `𝔽₃`**: the point at infinity and the three points
`(0, 0)`, `(1, 0)` and `(2, 0)` of order two. -/
theorem natCard_point_zmod_three : Nat.card (curve (ZMod 3)).toAffine.Point = 4 :=
  (curve (ZMod 3)).pointCount_eq_card_point.symm.trans WorkedExamples.pointCount_curveX3SubX

/-- **The translations of the function field of `y² = x³ - x` over `𝔽₃` form a group of order
`4`**, one translation for each of its four rational points. -/
theorem natCard_range_translationHom_zmod_three :
    Nat.card (Affine.translationHom (curve (ZMod 3)).toAffine).range = 4 := by
  rw [Affine.natCard_range_translationHom, natCard_point_zmod_three]

/-- **The class number of the function field of `y² = x³ - x` over `𝔽₃` is `4`**: its degree-zero
divisor class group is the group of its four rational points. -/
theorem classNumber_zmod_three :
    Divisor.classNumber (curve (ZMod 3)).toAffine.isFunctionField = 4 := by
  rw [Divisor.classNumber_def, ← natCard_point_zmod_three]
  exact Nat.card_congr (curve (ZMod 3)).toAffine.pointEquivDegreeZeroDivisorClass.toEquiv.symm

/-- **Over a separably closed field of characteristic other than two, the translations of the
function field of `y² = x³ - x` form an infinite group**, the curve having infinitely many
points. This applies to an algebraic closure of `𝔽₃`. -/
theorem infinite_range_translationHom (K : Type*) [Field K] [DecidableEq K] [IsSepClosed K]
    [NeZero (2 : K)] : Infinite (Affine.translationHom (curve K).toAffine).range :=
  (Affine.infinite_range_translationHom_iff _).mpr inferInstance

end TauCeti.CurveX3SubX
