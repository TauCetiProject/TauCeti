/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
-- Proof-only: the divisor of a prime of the coordinate ring, in terms of multiplicities.
import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel

/-!
# The divisor of a vertical line on an elliptic curve

The vertical line through an affine point `P = (x₀, y₀)` of an elliptic curve meets the curve again
at `-P`, and at the origin `O`. So the function `x - x₀` has divisor `(P) + (-P) - 2(O)`. In the
affine coordinate ring this is the factorisation of the ideal of `x - x₀` as the product of the
maximal ideals of `P` and `-P` (Mathlib's `WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul`);
at `O` the function `x` has a double pole.

## Main results

* `WeierstrassCurve.Affine.principal_eq_of_eq_genericX_sub_algebraMap`: the divisor of `x - x₀`.
* `WeierstrassCurve.Affine.principal_eq_two_zsmul_of_eq_genericX_sub_algebraMap`: for `P` of order
  two, the divisor of `x - x₀` is `2((P) - (O))`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- **The divisor of a vertical line**: for a point `P = (x₀, y₀)`, the function `x - x₀` has
divisor `(P) + (-P) - 2(O)`. For `P` of order two this is `2(P) - 2(O)`. -/
theorem principal_eq_of_eq_genericX_sub_algebraMap {x y : F} (h : W.Nonsingular x y)
    {z : W.FunctionFieldˣ} (hz : (z : W.FunctionField) =
      W.genericX - algebraMap F W.FunctionField x) :
    Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (.some x y h)).val +
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (-.some x y h)).val -
        (2 : ℤ) • WeilDivisor.ofPoint (Place.infinity W) := by
  ext Q
  rw [Point.neg_some, coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some,
    Divisor.coeff_principal, hz, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
    WeilDivisor.coeff_zsmul]
  rcases Q.eq_infinity_or_existsUnique_eq_ofPrime with rfl | ⟨q, rfl, -⟩
  · have hv : W.infinityPlace (algebraMap F W.FunctionField x) ≤ 1 := by simp
    rw [WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      Place.ord_eq_iff_valuation_eq_exp_neg _ (sub_ne_zero.2 (W.genericX_ne_algebraMap x)),
      Place.valuation_infinity, Valuation.map_sub_eq_of_lt_left, infinityPlace_genericX]
    · norm_num
    · rw [infinityPlace_genericX]
      exact hv.trans_lt (by decide)
  · -- the ideal of `x - x₀` is the product of the ideals of `P` and `-P`
    rw [WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _).symm, ← algebraMap_XClass,
      Place.ord_ofPrime_algebraMap, ← CoordinateRing.XIdeal, ← CoordinateRing.XYIdeal_neg_mul h,
      multiplicity_mul q.prime, Nat.cast_add, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      Divisor.coeff_ofPoint_ofPrime_eq_multiplicity]
    · simp [add_comm]
    · rw [CoordinateRing.XYIdeal_neg_mul h, CoordinateRing.XIdeal]
      exact FiniteMultiplicity.of_prime_left q.prime
        (mt Ideal.span_singleton_eq_bot.1 (CoordinateRing.XClass_ne_zero x))

/-- **The divisor of a vertical line through a point of order two**: for a point `P = (x₀, y₀)`
with `-P = P`, the function `x - x₀` has divisor `2((P) - (O))`. -/
theorem principal_eq_two_zsmul_of_eq_genericX_sub_algebraMap {x y : F} (h : W.Nonsingular x y)
    (hP : -Point.some x y h = Point.some x y h) {z : W.FunctionFieldˣ}
    (hz : (z : W.FunctionField) = W.genericX - algebraMap F W.FunctionField x) :
    Divisor.principal W.isFunctionField z =
      (2 : ℤ) • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (.some x y h)).val -
        WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [W.principal_eq_of_eq_genericX_sub_algebraMap h hz, hP]
  abel

end WeierstrassCurve.Affine
