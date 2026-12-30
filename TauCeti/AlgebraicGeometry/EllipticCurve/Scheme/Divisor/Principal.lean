/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField

/-!
# Principal divisors on the projective model of an elliptic curve

Let `W` be an elliptic Weierstrass curve over a field `K` and `E = projModel W` its projective
model. The codimension-one points of `E` are the places of the function field `K(W)` of the affine
equation (`WeierstrassCurve.projModelCodimensionOnePointEquivPlace`). Reindexing along this
bijection carries the divisor on `E` of a rational function `f` to the divisor on `K(W)` of the
corresponding element of `K(W)`
(`WeierstrassCurve.domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor`), so the
divisor calculus of `K(W)` computes principal divisors on `E`.

In particular Abel's criterion holds on `E`: for rational points `P` and `Q`, the Weil divisor
`[P] - [Q]` of `E` is principal exactly when `P = Q`
(`WeierstrassCurve.exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff`), as it is on `K(W)`
(`WeierstrassCurve.Affine.exists_principal_eq_ofPoint_sub_ofPoint_iff`).

## Main results

* `WeierstrassCurve.domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor`: principal
  divisors on `projModel W` are principal divisors of `K(W)`.
* `WeierstrassCurve.exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff`: `[P] - [Q]` is principal
  on `projModel W` exactly when `P = Q`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.5.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.6.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

-- The divisor theory of schemes uses the `K`-algebra structure on the function field of the
-- projective model defined by its structure morphism; see `Scheme/Place.lean`.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- **Principal divisors on the projective model are principal divisors of `K(W)`**: reindexing
the divisor on `projModel W` of a nonzero rational function `f` along the point–place bijection
gives the divisor on `K(W)` of the corresponding element of `K(W)`. -/
theorem domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor
    (f : W.projModel.functionFieldˣ) :
    Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace
        ((WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor (Additive.ofMul f)) =
      Divisor.principal W.toAffine.isFunctionField
        (Units.map (W.projModelFunctionFieldEquiv : W.projModel.functionField →* _) f) := by
  have he : W.projModelCodimensionOnePointEquivPlace =
      (CodimensionOnePoint.equivPlace (valuativeCriterionExistence_projModel W) Fact.out).trans
        (Place.equivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
          (projModelFunctionFieldEquiv_algebraMap W)) :=
    Equiv.ext fun y ↦ by
      rw [projModelCodimensionOnePointEquivPlace_apply, Equiv.trans_apply,
        CodimensionOnePoint.equivPlace_apply]
  rw [he]
  exact SchemeWeilDivisor.domCongr_equivPlace_trans_equivOfRingEquiv_principalDivisor _ _
    (isFunctionField_functionField_projModel W) _ _ _ _ f

/-- **Abel's criterion on the projective model** (Silverman III.3.5): for rational points `P` and
`Q`, the Weil divisor `[P] - [Q]` of `projModel W` is the divisor of a rational function exactly
when `P = Q`. -/
theorem exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff (P Q : W.toAffine.Point) :
    (∃ f : W.projModel.functionFieldˣ,
      (WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor (Additive.ofMul f) =
        WeilDivisor.ofPoint (W.projModelDegreeOnePoint P).val -
          WeilDivisor.ofPoint (W.projModelDegreeOnePoint Q).val) ↔ P = Q := by
  rw [← W.toAffine.exists_principal_eq_ofPoint_sub_ofPoint_iff]
  let e : W.projModel.functionFieldˣ ≃* W.toAffine.FunctionFieldˣ :=
    Units.mapEquiv (W.projModelFunctionFieldEquiv : W.projModel.functionField ≃* _)
  refine e.toEquiv.exists_congr fun f ↦ ?_
  rw [← (Finsupp.domCongr W.projModelCodimensionOnePointEquivPlace).injective.eq_iff,
    domCongr_projModelCodimensionOnePointEquivPlace_principalDivisor, map_sub,
    WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint,
    projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
    projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint]
  exact Eq.congr_left (congrArg _ (Units.ext (by simp [e])))

end WeierstrassCurve
