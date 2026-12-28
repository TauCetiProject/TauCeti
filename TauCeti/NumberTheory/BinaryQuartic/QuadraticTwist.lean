/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Short
public import TauCeti.NumberTheory.BinaryQuartic.CurveIJ

/-!
# Quadratic twists of the curve `E_{I,J}`

The curve `E_{I,J} : Y² = X³ - 27IX - 27J` is short, so its twist by `l` is read off from the
short model `y² = x³ + l²Ax + l³B`: it scales `(I, J)` by `(l², l³)`. This file records this for
the twists `WeierstrassCurve.quadraticTwistOf` and `WeierstrassCurve.quadraticTwist`, using the
corresponding results for short curves in
`TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Short`.

## Main results

* `TauCeti.BinaryQuartic.quadraticTwistOf_zero_curveIJ`: the twist of `E_{I,J}` by the parameters
  `(0, n)` is `E_{(-4n)²I, (-4n)³J}`.
* `TauCeti.BinaryQuartic.exists_smul_quadraticTwistOf_zero_neg_eq_curveIJ` and
  `TauCeti.BinaryQuartic.exists_smul_quadraticTwist_eq_curveIJ`: the twist of `E_{I,J}` by
  `(0, -l)` when `2` is a unit, and the twist by a separable quadratic extension `K(√l)`, are
  isomorphic to `E_{l²I, l³J}`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.5.4
-/

public section

namespace TauCeti.BinaryQuartic

open WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (I J : R)

/-- The twist of `E_{I,J}` by the parameters `(0, n)` of a square root of `-n` is
`E_{(-4n)²I, (-4n)³J}`. -/
theorem quadraticTwistOf_zero_curveIJ (n : R) :
    (curveIJ I J).quadraticTwistOf 0 n = curveIJ ((-4 * n) ^ 2 * I) ((-4 * n) ^ 3 * J) := by
  rw [curveIJ_eq_shortCurve, quadraticTwistOf_zero_shortCurve, curveIJ_eq_shortCurve]
  congr 1 <;> ring

/-- **The twist of `E_{I,J}` by `l`.** When `2` is a unit, the twist of `E_{I,J}` by the
parameters `(0, -l)` of a square root of `l` is isomorphic to `E_{l²I, l³J}`. -/
theorem exists_smul_quadraticTwistOf_zero_neg_eq_curveIJ (h2 : IsUnit (2 : R)) (l : R) :
    ∃ C : VariableChange R,
      C • (curveIJ I J).quadraticTwistOf 0 (-l) = curveIJ (l ^ 2 * I) (l ^ 3 * J) := by
  obtain ⟨C, hC⟩ :=
    exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve (-27 * I) (-27 * J) h2 l
  refine ⟨C, ?_⟩
  rw [curveIJ_eq_shortCurve, hC, curveIJ_eq_shortCurve]
  congr 1 <;> ring

end CommRing

/-- **The twist of `E_{I,J}` by a quadratic extension `K(√l)`.** If `θ ∉ K` is a square root of
`l` in a separable quadratic extension `L/K`, the quadratic twist of `E_{I,J}` by `L` is
isomorphic over `K` to `E_{l²I, l³J}`. -/
theorem exists_smul_quadraticTwist_eq_curveIJ {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (I J : K) {l : K} {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθl : θ ^ 2 = algebraMap K L l) :
    ∃ C : VariableChange K,
      C • (curveIJ I J).quadraticTwist L = curveIJ (l ^ 2 * I) (l ^ 3 * J) := by
  obtain ⟨C, hC⟩ := exists_smul_quadraticTwist_eq_shortCurve (-27 * I) (-27 * J) hθ hθl
  refine ⟨C, ?_⟩
  rw [curveIJ_eq_shortCurve, hC, curveIJ_eq_shortCurve]
  congr 1 <;> ring

end TauCeti.BinaryQuartic
