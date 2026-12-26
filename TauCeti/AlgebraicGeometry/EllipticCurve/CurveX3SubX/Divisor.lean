/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Line

/-!
# The divisor of `x` on `y² = x³ - x`

Away from characteristic two, `E : y² = x³ - x` is an elliptic curve, and `T₀ = (0, 0)` is a point
of order two on it. This file compares divisors on the function field `K(E)` with Weil divisors on
the projective model `projModel E` at this point.

The divisor `(T₀) - (O)` is not principal: by Abel's theorem for elliptic curves a divisor
`(P) - (O)` is principal only for `P = O`, and `T₀ ≠ O`. Twice it is principal: the vertical line
`x = 0` through `T₀` meets `E` only at `T₀`, doubly since `-T₀ = T₀`, and `x` has a double pole at
`O`, so `div x = 2 (T₀) - 2 (O)`. Both statements hold on the function field and, through the
point–place dictionary of `projModel E`, for the Weil divisors of the scheme; so the class of
`(T₀) - (O)` has order exactly two on either side.

## Main results

* `TauCeti.CurveX3SubX.not_exists_principal_eq_ofPoint_pointZero_sub_infinity` and
  `TauCeti.CurveX3SubX.principal_unitX`: on `K(E)`, `(T₀) - (O)` is not principal
  and `div x = 2 ((T₀) - (O))`.
* `TauCeti.CurveX3SubX.not_exists_principalDivisor_eq_ofPoint_pointZero_sub_ofPoint_zero` and
  `TauCeti.CurveX3SubX.principalDivisor_genericX_eq_two_zsmul`: the same for Weil divisors on
  `projModel E`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4 and III.3.5.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.6.10.2.
-/

public section

open WeierstrassCurve AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.CurveX3SubX

variable (K : Type*) [Field K]

/-- The coordinate function `x` of `y² = x³ - x`, as a unit of the function field. -/
noncomputable def unitX : (curve K).toAffine.FunctionFieldˣ :=
  .mk0 (Affine.genericX _) (by simpa using Affine.genericX_ne_algebraMap (curve K).toAffine 0)

/-- The underlying element of `unitX` is the coordinate function `x`. -/
@[simp]
theorem coe_unitX : (unitX K : (curve K).toAffine.FunctionField) = Affine.genericX _ := (rfl)

variable {K} [NeZero (2 : K)]

/-- **`(T₀) - (O)` is not principal on `K(E)`**: no function of `y² = x³ - x` has divisor
`(T₀) - (O)` for `T₀ = (0, 0)`, since `T₀` is not the point at infinity. -/
theorem not_exists_principal_eq_ofPoint_pointZero_sub_infinity :
    ¬∃ z : (curve K).toAffine.FunctionFieldˣ,
      Divisor.principal (curve K).toAffine.isFunctionField z =
        WeilDivisor.ofPoint ((curve K).toAffine.pointEquivDegreeOnePlace (pointZero K)).val -
          WeilDivisor.ofPoint (Place.infinity (curve K).toAffine) := by
  rw [(curve K).toAffine.exists_principal_eq_ofPoint_sub_infinity_iff]
  exact pointZero_ne_zero

variable (K) in
/-- **`div x = 2 ((T₀) - (O))` on `K(E)`**: on `y² = x³ - x` the function `x` vanishes to order two
at the point `T₀ = (0, 0)` of order two, has a double pole at `O`, and no other zeros or poles. -/
theorem principal_unitX :
    Divisor.principal (curve K).toAffine.isFunctionField
        (unitX K) =
      (2 : ℤ) • (WeilDivisor.ofPoint
          ((curve K).toAffine.pointEquivDegreeOnePlace (pointZero K)).val -
        WeilDivisor.ofPoint (Place.infinity (curve K).toAffine)) := by
  have h₀ : (curve K).toAffine.Nonsingular 0 0 :=
    Affine.nonsingular_zero.mpr ⟨curve_a₆ K, .inr (by simp)⟩
  rw [pointZero_eq_some h₀]
  exact (curve K).toAffine.principal_eq_two_zsmul_of_eq_genericX_sub_algebraMap h₀
    (by rw [← pointZero_eq_some h₀]; exact (neg_eq_self_iff _).2 (.inr (.inl rfl))) (by simp)

/-- **`(T₀) - (O)` is not principal on the projective model**: no rational function on the
projective model of `y² = x³ - x` has divisor `[T₀] - [O]`, for the codimension-one points of
`T₀ = (0, 0)` and of the zero section `O`. -/
theorem not_exists_principalDivisor_eq_ofPoint_pointZero_sub_ofPoint_zero :
    ¬∃ z : (curve K).projModel.functionFieldˣ,
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme (curve K).projModel).principalDivisor
          (Additive.ofMul z) =
        AlgebraicGeometry.WeilDivisor.ofPoint
            ((curve K).projModelDegreeOnePoint (pointZero K)).val -
          AlgebraicGeometry.WeilDivisor.ofPoint (curve K).projModelZeroPoint := by
  rw [exists_principalDivisor_eq_ofPoint_sub_ofPoint_projModelZeroPoint_iff]
  exact pointZero_ne_zero

/-- **`div x = 2 ([T₀] - [O])` on the projective model**: the rational function `x` on the
projective model of `y² = x³ - x` has divisor twice `[T₀] - [O]`, for the codimension-one points of
`T₀ = (0, 0)` and of the zero section `O`. -/
theorem principalDivisor_genericX_eq_two_zsmul :
    (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme (curve K).projModel).principalDivisor
        (Additive.ofMul (Units.map
          ((curve K).projModelFunctionFieldEquiv.symm : _ →* (curve K).projModel.functionField)
          (unitX K))) =
      (2 : ℤ) • (AlgebraicGeometry.WeilDivisor.ofPoint
          ((curve K).projModelDegreeOnePoint (pointZero K)).val -
        AlgebraicGeometry.WeilDivisor.ofPoint (curve K).projModelZeroPoint) := by
  have h₀ : (curve K).toAffine.Nonsingular 0 0 :=
    Affine.nonsingular_zero.mpr ⟨curve_a₆ K, .inr (by simp)⟩
  rw [pointZero_eq_some h₀]
  exact (curve K).principalDivisor_eq_two_zsmul_of_eq_genericX_sub_algebraMap h₀
    (by rw [← pointZero_eq_some h₀]; exact (neg_eq_self_iff _).2 (.inr (.inl rfl))) (by simp)

end TauCeti.CurveX3SubX
