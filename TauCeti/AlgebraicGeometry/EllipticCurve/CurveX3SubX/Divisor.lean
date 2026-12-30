/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.BlochCorrection.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Divisor.Principal
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum

/-!
# The divisor `[T₀] - [O]` on `y² = x³ - x`, on the function field and on the curve

Let `K` be a field of characteristic other than two, `E` the elliptic curve `y² = x³ - x` over `K`,
`O` its origin and `T₀ = (0, 0)`, a point of order two. This file compares, on the function field
`K(E)` and on the projective model `projModel E`, the divisor `[T₀] - [O]`:

* it is not principal, because `T₀ ≠ O` (Abel's criterion,
  `WeierstrassCurve.Affine.exists_principal_eq_ofPoint_sub_ofPoint_iff` on `K(E)` and
  `WeierstrassCurve.exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff` on `projModel E`);
* twice it is the divisor of the coordinate function `x`, which has a double zero at `T₀` and a
  double pole at `O` (`TauCeti.CurveX3SubX.principal_unitX` on `K(E)`).

So the class of `[T₀] - [O]` has order exactly two in the divisor class group, on both sides of
the point–place dictionary.

## Main results

* `TauCeti.CurveX3SubX.not_exists_principal_eq_ofPoint_pointZero_sub_infinity`: `(T₀) - (O)` is
  not principal on `K(E)`.
* `TauCeti.CurveX3SubX.not_exists_principalDivisor_eq_ofPoint_pointZero_sub_zeroPoint`:
  `[T₀] - [O]` is not principal on `projModel E`.
* `TauCeti.CurveX3SubX.principalDivisor_unitX`: on `projModel E`, the divisor of `x` is
  `2 ([T₀] - [O])`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.5.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.CurveX3SubX

variable (K : Type*) [Field K] [NeZero (2 : K)]

/-- **`(T₀) - (O)` is not principal on `K(E)`**: no function on `y² = x³ - x` has divisor
`(T₀) - (O)`, because `T₀ ≠ O`. -/
theorem not_exists_principal_eq_ofPoint_pointZero_sub_infinity :
    ¬∃ z : (curve K).toAffine.FunctionFieldˣ, Divisor.principal (isFunctionField _) z =
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointZero K)).val -
        WeilDivisor.ofPoint (Place.infinity _) := by
  rw [← coe_pointEquivDegreeOnePlace_zero, exists_principal_eq_ofPoint_sub_ofPoint_iff]
  exact pointZero_ne_zero

-- The divisor theory of schemes uses the `K`-algebra structure on the function field of the
-- projective model defined by its structure morphism; see `Scheme/Place.lean`.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- **`[T₀] - [O]` is not principal on the projective model**: no rational function on the
projective cubic `y² = x³ - x` has divisor `[T₀] - [O]`, because `T₀ ≠ O`. -/
theorem not_exists_principalDivisor_eq_ofPoint_pointZero_sub_zeroPoint :
    ¬∃ f : (curve K).projModel.functionFieldˣ,
      (WeilDivisor.OrderSystem.ofScheme (curve K).projModel).principalDivisor (Additive.ofMul f) =
        WeilDivisor.ofPoint ((curve K).projModelDegreeOnePoint (pointZero K)).val -
          WeilDivisor.ofPoint (curve K).projModelZeroPoint := by
  rw [← coe_projModelDegreeOnePoint_zero, exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff]
  exact pointZero_ne_zero

/-- **The divisor of `x` on the projective model is `2 ([T₀] - [O])`**: the rational function on
the projective cubic `y² = x³ - x` corresponding to the coordinate `x` of the function field has
a double zero at `T₀`, a double pole at `O`, and no other zeros or poles. -/
theorem principalDivisor_unitX :
    (WeilDivisor.OrderSystem.ofScheme (curve K).projModel).principalDivisor
        (Additive.ofMul (Units.map
          ((curve K).projModelFunctionFieldEquiv.symm : (curve K).toAffine.FunctionField →* _)
          (unitX K))) =
      (2 : ℤ) • (WeilDivisor.ofPoint ((curve K).projModelDegreeOnePoint (pointZero K)).val -
        WeilDivisor.ofPoint (curve K).projModelZeroPoint) := by
  rw [← (Finsupp.domCongr (curve K).projModelCodimensionOnePointEquivPlace).injective.eq_iff,
    domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor]
  refine (congrArg (Divisor.principal (isFunctionField _))
    (Units.ext (v := unitX K) (by simp))).trans ?_
  rw [principal_unitX, map_zsmul, map_sub, WeilDivisor.domCongr_ofPoint,
    WeilDivisor.domCongr_ofPoint, projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
    projModelCodimensionOnePointEquivPlace_projModelZeroPoint]

end TauCeti.CurveX3SubX
