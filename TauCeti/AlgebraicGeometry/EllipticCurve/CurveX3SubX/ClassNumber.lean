/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The class number and the translations of `y² = x³ - x` over `𝔽₃`

Over `𝔽₃` every `x` satisfies `x³ = x`, so the affine points of `E : y² = x³ - x` are the
solutions of `y² = 0`: the three points `T₀ = (0, 0)`, `T₁ = (1, 0)` and `T₋₁ = (2, 0)` on the
line `y = 0`. With the point at infinity `O` they are all the points of `E(𝔽₃)`, so every point of
`E(𝔽₃)` has order dividing two.

Through the function field `𝔽₃(E)`, of genus one, these four points are its four places of
degree one, and they are its four degree-zero divisor classes, so the class number of `𝔽₃(E)` is
`4`. Translating by a point is an automorphism of `𝔽₃(E)` over `𝔽₃`, faithfully, so the
translations form a subgroup of order `4` of `Aut(𝔽₃(E) / 𝔽₃)`. Over an algebraic closure of
`𝔽₃`, or any separably closed field of characteristic other than two, `E` has infinitely many
points, and the translations are infinite.

## Main results

* `TauCeti.CurveX3SubX.eq_zero_or_eq_pointZero_or_eq_pointOne_or_eq_pointNegOne_of_zmod_three`:
  the points of `E(𝔽₃)` are `O`, `T₀`, `T₁` and `T₋₁`.
* `TauCeti.CurveX3SubX.natCard_point_zmod_three`: `E(𝔽₃)` has four points.
* `TauCeti.CurveX3SubX.natCard_degree_eq_one_zmod_three`: `𝔽₃(E)` has four places of degree one.
* `TauCeti.CurveX3SubX.classNumber_zmod_three`: the class number of `𝔽₃(E)` is `4`.
* `TauCeti.CurveX3SubX.natCard_range_translationHom_zmod_three`: the translations of `𝔽₃(E)`
  form a group of order `4`.
* `TauCeti.CurveX3SubX.infinite_range_translationHom_of_isSepClosed`: over a separably closed
  field, such as an algebraic closure of `𝔽₃`, the translations are infinite.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  §5.1 and Exercise 6.14.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4.
-/

public section

open WeierstrassCurve

namespace TauCeti.CurveX3SubX

/-- **The points of `y² = x³ - x` over `𝔽₃`** are the point at infinity and the three points
`(0, 0)`, `(1, 0)` and `(-1, 0) = (2, 0)`: since `x³ = x` for every `x ∈ 𝔽₃`, an affine point has
`y² = 0`. -/
theorem eq_zero_or_eq_pointZero_or_eq_pointOne_or_eq_pointNegOne_of_zmod_three
    (T : (curve (ZMod 3)).toAffine.Point) :
    T = 0 ∨ T = pointZero (ZMod 3) ∨ T = pointOne (ZMod 3) ∨ T = pointNegOne (ZMod 3) := by
  refine (neg_eq_self_iff T).mp ?_
  cases T with
  | zero => rfl
  | some x y h =>
    have hy : y ^ 2 = 0 := by
      rw [(equation_iff x y).mp h.1, ZMod.pow_card x, sub_self]
    simp [pow_eq_zero_iff two_ne_zero |>.mp hy, Affine.negY]

/-- **`y² = x³ - x` has four points over `𝔽₃`**, the point at infinity included. -/
theorem natCard_point_zmod_three : Nat.card (curve (ZMod 3)).toAffine.Point = 4 := by
  rw [← pointCount_eq_card_point, WorkedExamples.pointCount_curveX3SubX]

/-- **The function field of `y² = x³ - x` over `𝔽₃` has four places of degree one**, the places of
`O`, `(0, 0)`, `(1, 0)` and `(2, 0)`. -/
theorem natCard_degree_eq_one_zmod_three :
    Nat.card {P : Place (ZMod 3) (curve (ZMod 3)).toAffine.FunctionField // P.degree = 1} = 4 := by
  rw [← Nat.card_congr (curve (ZMod 3)).toAffine.pointEquivDegreeOnePlace, natCard_point_zmod_three]

/-- **The class number of the function field of `y² = x³ - x` over `𝔽₃` is `4`**: its degree-zero
divisor classes are the classes of `(P) - (O)` for the four points `P`. -/
theorem classNumber_zmod_three :
    Divisor.classNumber (curve (ZMod 3)).toAffine.isFunctionField = 4 := by
  rw [Affine.classNumber_eq_natCard_point, natCard_point_zmod_three]

/-- **The translations of the function field of `y² = x³ - x` over `𝔽₃` form a group of order
`4`**, the class number: one translation for each point. -/
theorem natCard_range_translationHom_zmod_three :
    Nat.card (Affine.translationHom (curve (ZMod 3)).toAffine).range = 4 := by
  rw [Affine.natCard_range_translationHom, natCard_point_zmod_three]

/-- **Over a separably closed field the translations of the function field of `y² = x³ - x` are
infinite**, away from characteristic two, for instance over an algebraic closure of `𝔽₃`: an
elliptic curve has infinitely many points over a separably closed field. -/
theorem infinite_range_translationHom_of_isSepClosed (K : Type*) [Field K] [IsSepClosed K]
    [DecidableEq K] [NeZero (2 : K)] :
    Infinite (Affine.translationHom (curve K).toAffine).range :=
  (Affine.infinite_range_translationHom_iff _).mpr inferInstance

end TauCeti.CurveX3SubX
