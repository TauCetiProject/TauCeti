/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XSqAddOne

/-!
# Weil divisors on the projective line and divisors of `k(X)`

The closed points of the projective line `ℙ¹_k` over a field `k` are the places of the rational
function field `k(X)` (`TauCeti.AlgebraicGeometry.projectiveLine.equivPlace`). Reindexing finite
formal sums along this bijection carries Weil divisors of `ℙ¹_k` to divisors of `k(X)`. This file
shows that it carries principal divisors to principal divisors and the prime divisor of a closed
point to the divisor of a place of the same degree, and computes two examples on both sides of the
comparison.

* Over `ℚ`, or any field over which `X² + 1` is irreducible, the prime divisor of the closed point
  of `X² + 1` has degree `2`, the degree of the place of `X² + 1` of `k(X)`, although it has the
  single coefficient `1`. Over `ℚ` the residue field of this place is `ℚ(i)`
  (`TauCeti.Place.adicOfIrreducibleXSqAddOneResidueFieldEquiv`).
* The divisor of the affine coordinate `X₁ / X₀` of `ℙ¹_k` is `[0] - [∞]`, the scheme-theoretic
  form of `div x = P_X - P_∞` on `k(X)` (`TauCeti.Divisor.principal_X`).

## Main declarations

All in the namespace `TauCeti.AlgebraicGeometry.projectiveLine`:

* `ord_equivPlace`: the order of a rational function at a closed point is its order at the
  corresponding place of `k(X)`.
* `equivPlace_eq_trans`: `equivPlace` is the point–place bijection of `ℙ¹_k` followed by transport
  of places along `functionFieldEquiv`.
* `domCongr_equivPlace_principalDivisor`: reindexing along `equivPlace` carries the divisor of a
  rational function on `ℙ¹_k` to the divisor of the corresponding element of `k(X)`.
* `relativeDegree_ofPoint_equivPlace_symm`: the prime divisor of the closed point of a place `P`
  has degree `deg P`.
* `relativeDegree_ofPoint_X_sq_add_one`: when `X² + 1` is irreducible, for instance over `ℚ`,
  the prime divisor of the closed point of `X² + 1` has degree `2`.
* `principalDivisor_coordinateFunction`: the divisor of the affine coordinate is `[0] - [∞]`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- **Orders at a closed point of `ℙ¹_k` are orders at its place**: the order at
`equivPlace k x` of the image in `k(X)` of a rational function `f` on `ℙ¹_k` is the order of
vanishing of `f` at `x`. -/
@[simp]
theorem ord_equivPlace (x : CodimensionOnePoint (projectiveLine k))
    (f : (projectiveLine k).functionField) :
    (equivPlace k x).ord (functionFieldEquiv k f) = (projectiveLine k).ord f x := by
  rw [equivPlace_apply, Place.ord_map, AlgEquiv.symm_apply_apply,
    CodimensionOnePoint.toPlace_ord]

/-- `equivPlace` is the bijection of codimension-one points with places of the function field of
`ℙ¹_k`, followed by transport of places along `functionFieldEquiv`. -/
theorem equivPlace_eq_trans :
    equivPlace k = (CodimensionOnePoint.equivPlace
      (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
      (Scheme.IsCurveOver.coheight_le_one (k := k))).trans
        (Place.mapEquiv (functionFieldEquiv k)) :=
  Equiv.ext fun x ↦ by
    rw [equivPlace_apply, Equiv.trans_apply, CodimensionOnePoint.equivPlace_apply,
      Place.mapEquiv_apply]

/-- **Principal divisors on `ℙ¹_k` are principal divisors of `k(X)`**: reindexing the divisor of
a nonzero rational function `f` on `ℙ¹_k` along `equivPlace` gives the divisor of the
corresponding element of `k(X)`. -/
theorem domCongr_equivPlace_principalDivisor (f : (projectiveLine k).functionFieldˣ) :
    Finsupp.domCongr (equivPlace k)
        ((WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
          (Additive.ofMul f)) =
      Divisor.principal (IsFunctionField.ratFunc k)
        (Units.map (functionFieldEquiv k : (projectiveLine k).functionField →* RatFunc k) f) := by
  rw [equivPlace_eq_trans, Place.mapEquiv_eq_equivOfRingEquiv,
    SchemeWeilDivisor.domCongr_equivPlace_trans_equivOfRingEquiv_principalDivisor _ _
      Scheme.IsCurveOver.isFunctionField]
  -- `Place.mapEquiv_eq_equivOfRingEquiv` produces the units map of the underlying ring equivalence.
  exact congrArg _ (Units.ext (by
    rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, MonoidHom.coe_ofClass]
    exact congrFun (AlgEquiv.coe_toRingEquiv (functionFieldEquiv k)) _))

/-- **The prime divisor of a closed point has the degree of its place**: on `ℙ¹_k`, the prime
divisor of the closed point of a place `P` of `k(X)` has degree `deg P`. -/
theorem relativeDegree_ofPoint_equivPlace_symm (P : Place k (RatFunc k)) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint ((equivPlace k).symm P)) = P.degree := by
  rw [SchemeWeilDivisor.relativeDegree_ofPoint, ← degree_equivPlace, Equiv.apply_symm_apply]

/-- **The closed point of `X² + 1` has degree two**: when `X² + 1` is irreducible over `k`, for
instance over `ℚ` (`Polynomial.irreducible_X_sq_add_one`), the prime divisor of its closed point
on `ℙ¹_k` has degree `2`, the degree of the place of `X² + 1` of `k(X)`
(`TauCeti.Place.degree_adicOfIrreducible_X_sq_add_one`). Over `ℚ` the residue field of that
place is `ℚ(i)`. The prime divisor of the point has the single coefficient `1`, so an unweighted
count of coefficients would give `1`. -/
theorem relativeDegree_ofPoint_X_sq_add_one (h : Irreducible (X ^ 2 + 1 : k[X])) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint ((equivPlace k).symm (Place.adicOfIrreducible h))) = 2 := by
  rw [relativeDegree_ofPoint_equivPlace_symm, Place.degree_adicOfIrreducible_X_sq_add_one,
    Nat.cast_ofNat]

/-- **The divisor of the affine coordinate of `ℙ¹_k` is `[0] - [∞]`**: the rational function
`X₁ / X₀` has a simple zero at the closed point of the place of `X`, a simple pole at the closed
point of the place at infinity, and no other zeros or poles. Reindexed along `equivPlace` this is
`div x = P_X - P_∞` on `k(X)` (`TauCeti.Divisor.principal_X`). -/
theorem principalDivisor_coordinateFunction :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
        (Additive.ofMul (Units.mk0 (coordinateFunction k) (coordinateFunction_ne_zero k))) =
      WeilDivisor.ofPoint ((equivPlace k).symm (Place.adicOfIrreducible (irreducible_X (R := k)))) -
        WeilDivisor.ofPoint ((equivPlace k).symm (Place.infty k)) := by
  apply (Finsupp.domCongr (equivPlace k)).injective
  rw [domCongr_equivPlace_principalDivisor, map_sub, WeilDivisor.domCongr_ofPoint,
    WeilDivisor.domCongr_ofPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← Divisor.principal_X]
  exact congrArg _ (Units.ext (functionFieldEquiv_coordinateFunction k))

end TauCeti.AlgebraicGeometry.projectiveLine
