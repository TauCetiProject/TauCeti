/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.VerticalLine
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero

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
  `TauCeti.CurveX3SubX.principal_genericX_eq_two_smul`: on `K(E)`, `(T₀) - (O)` is not principal and
  `div x = 2 ((T₀) - (O))`.
* `TauCeti.CurveX3SubX.not_exists_principalDivisor_eq_ofPoint_pointZero_sub_ofPoint_zero` and
  `TauCeti.CurveX3SubX.principalDivisor_genericX_eq_two_smul`: the same for Weil divisors on
  `projModel E`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4 and III.3.5.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.6.10.2.
-/

public section

open WeierstrassCurve AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.CurveX3SubX

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **`(T₀) - (O)` is not principal on `K(E)`**: no function of `y² = x³ - x` has divisor
`(T₀) - (O)` for `T₀ = (0, 0)`, since `T₀` is not the point at infinity. -/
theorem not_exists_principal_eq_ofPoint_pointZero_sub_infinity :
    ¬∃ z : (curve K).toAffine.FunctionFieldˣ,
      Divisor.principal (curve K).toAffine.isFunctionField z =
        WeilDivisor.ofPoint ((curve K).toAffine.pointEquivDegreeOnePlace (pointZero K)).val -
          WeilDivisor.ofPoint (Place.infinity (curve K).toAffine) := by
  classical
  intro h
  have := ((curve K).toAffine.exists_principal_eq_sum_zsmul_iff {()} (fun _ ↦ 1)
    (fun _ ↦ pointZero K)).1 (by simpa only [Finset.sum_singleton, one_smul] using h)
  simp only [Finset.sum_singleton, one_smul] at this
  exact pointZero_ne_zero this

/-- **`div x = 2 ((T₀) - (O))` on `K(E)`**: on `y² = x³ - x` the function `x` vanishes to order two
at the point `T₀ = (0, 0)` of order two, has a double pole at `O`, and no other zeros or poles. -/
theorem principal_genericX_eq_two_smul :
    Divisor.principal (curve K).toAffine.isFunctionField
        (Units.mk0 (curve K).toAffine.genericX (curve K).toAffine.transcendental_genericX.ne_zero) =
      (2 : ℤ) • (WeilDivisor.ofPoint
          ((curve K).toAffine.pointEquivDegreeOnePlace (pointZero K)).val -
        WeilDivisor.ofPoint (Place.infinity (curve K).toAffine)) := by
  classical
  have h₀ : (curve K).toAffine.Nonsingular 0 0 :=
    Affine.nonsingular_zero.mpr ⟨curve_a₆ K, .inr (by simp)⟩
  have hneg : -pointZero K = pointZero K := (neg_eq_self_iff _).2 (.inr (.inl rfl))
  rw [pointZero_eq_some h₀] at hneg ⊢
  rw [(curve K).toAffine.principal_eq_of_eq_genericX_sub_algebraMap h₀ (by simp), hneg]
  abel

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
  rintro ⟨z, hz⟩
  refine not_exists_principal_eq_ofPoint_pointZero_sub_infinity
    ⟨Units.map ((curve K).projModelFunctionFieldEquiv : _ →* (curve K).toAffine.FunctionField) z,
      ?_⟩
  rw [← domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor, hz, map_sub,
    AlgebraicGeometry.WeilDivisor.domCongr_ofPoint, AlgebraicGeometry.WeilDivisor.domCongr_ofPoint,
    projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
    projModelCodimensionOnePointEquivPlace_projModelZeroPoint]

/-- **`div x = 2 ([T₀] - [O])` on the projective model**: the rational function `x` on the
projective model of `y² = x³ - x` has divisor twice `[T₀] - [O]`, for the codimension-one points of
`T₀ = (0, 0)` and of the zero section `O`. -/
theorem principalDivisor_genericX_eq_two_smul :
    (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme (curve K).projModel).principalDivisor
        (Additive.ofMul (Units.map
          ((curve K).projModelFunctionFieldEquiv.symm : _ →* (curve K).projModel.functionField)
          (Units.mk0 (curve K).toAffine.genericX
            (curve K).toAffine.transcendental_genericX.ne_zero))) =
      (2 : ℤ) • (AlgebraicGeometry.WeilDivisor.ofPoint
          ((curve K).projModelDegreeOnePoint (pointZero K)).val -
        AlgebraicGeometry.WeilDivisor.ofPoint (curve K).projModelZeroPoint) := by
  apply (Finsupp.domCongr (curve K).projModelCodimensionOnePointEquivPlace).injective
  rw [domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor, map_zsmul, map_sub,
    AlgebraicGeometry.WeilDivisor.domCongr_ofPoint, AlgebraicGeometry.WeilDivisor.domCongr_ofPoint,
    projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
    projModelCodimensionOnePointEquivPlace_projModelZeroPoint, ← principal_genericX_eq_two_smul]
  exact congrArg _ (Units.ext (by simp))

end TauCeti.CurveX3SubX
