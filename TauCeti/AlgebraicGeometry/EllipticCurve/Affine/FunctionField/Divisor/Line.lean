/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
-- Proof-only: the divisor of a prime of the coordinate ring, in terms of multiplicities.
import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
-- Proof-only: `x - a` and `y - b` vanish at the place of the point `(a, b)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction

/-!
# The divisor of a line on an elliptic curve

A line meets an elliptic curve in three points, counted with multiplicity, whose sum is zero.

* The vertical line through an affine point `P = (x₀, y₀)` meets the curve again at `-P`, and at
  the origin `O`. So the function `x - x₀` has divisor `(P) + (-P) - 2(O)`. In the affine coordinate
  ring this is the factorisation of the ideal of `x - x₀` as the product of the maximal ideals of
  `P` and `-P` (Mathlib's `WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul`); at `O` the
  function `x` has a double pole.
* The line through two affine points `P` and `Q` with `Q ≠ -P`, the tangent line if `P = Q`, meets
  the curve again at `-(P + Q)`. So the function `y - (ℓ (x - x₁) + y₁)`, with `ℓ` the slope of the
  line, has divisor `(P) + (Q) + (-(P + Q)) - 3(O)`. In the affine coordinate ring this is a
  factorisation into three maximal ideals, which follows from Mathlib's
  `WeierstrassCurve.Affine.CoordinateRing.XYIdeal_mul_XYIdeal`; at `O` the function `y` has a triple
  pole.

## Main results

* `WeierstrassCurve.Affine.principal_eq_of_eq_genericX_sub_algebraMap`: the divisor of `x - x₀`.
* `WeierstrassCurve.Affine.CoordinateRing.YIdeal_linePolynomial_slope_eq_mul`: the ideal of the
  line through `P` and `Q` is the product of the maximal ideals of `P`, `Q` and `-(P + Q)`.
* `WeierstrassCurve.Affine.principal_eq_of_eq_genericY_sub_line`: the divisor of
  `y - (ℓ (x - x₁) + y₁)`.
* `WeierstrassCurve.Affine.valuation_pointPlace_linear_sub_lt_one`: at the place of a point
  `(x₀, y₀)`, the function `a x + b y + c` has value `a x₀ + b y₀ + c`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 and III.3.4.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain Polynomial
open scoped WithZero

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

/-- The line through `P = (x₁, y₁)` and `Q = (x₂, y₂)`, with `Q ≠ -P`, in the coordinate ring: its
ideal is the product of the maximal ideals of `P`, `Q` and `-(P + Q)`. -/
theorem CoordinateRing.YIdeal_linePolynomial_slope_eq_mul [DecidableEq F] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    CoordinateRing.YIdeal W (linePolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂)) =
      CoordinateRing.XYIdeal W x₁ (C y₁) * CoordinateRing.XYIdeal W x₂ (C y₂) *
        CoordinateRing.XYIdeal W (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))
          (C (W.negAddY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))) := by
  have h₃ := nonsingular_add h₁ h₂ hxy
  have hne : CoordinateRing.XYIdeal W (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))
      (C (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))) ≠ ⊥ := by
    rw [← CoordinateRing.pointPlace_asIdeal h₃.1]
    exact (CoordinateRing.pointPlace h₃.1).ne_bot
  refine mul_right_cancel₀ hne ?_
  rw [← CoordinateRing.XYIdeal_mul_XYIdeal h₁.1 h₂.1 hxy, ← CoordinateRing.XYIdeal_neg_mul h₃,
    addY, negY_negY]
  ac_rfl

/-- **The divisor of a line**: the line through the points `P = (x₁, y₁)` and `Q = (x₂, y₂)`, with
`Q ≠ -P`, has divisor `(P) + (Q) + (-(P + Q)) - 3(O)`. For `P = Q` this is the tangent line at
`P`. -/
theorem principal_eq_of_eq_genericY_sub_line [DecidableEq F] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) {z : W.FunctionFieldˣ}
    (hz : (z : W.FunctionField) = W.genericY -
      (algebraMap F W.FunctionField (W.slope x₁ x₂ y₁ y₂) *
        (W.genericX - algebraMap F W.FunctionField x₁) + algebraMap F W.FunctionField y₁)) :
    Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (.some x₁ y₁ h₁)).val +
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (.some x₂ y₂ h₂)).val +
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (-(.some x₁ y₁ h₁ + .some x₂ y₂ h₂))).val -
        (3 : ℤ) • WeilDivisor.ofPoint (Place.infinity W) := by
  set ℓ := W.slope x₁ x₂ y₁ y₂ with hℓ
  have hzr : (z : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField
      (CoordinateRing.YClass W (linePolynomial x₁ y₁ ℓ)) := by
    rw [hz, CoordinateRing.YClass, linePolynomial, map_sub, map_sub, ← genericY_def]
    simp only [← algebraMap_mk_C_C, genericX_def, map_add, map_mul, map_sub]
  ext Q
  rw [Point.add_some hxy, Point.neg_some, coe_pointEquivDegreeOnePlace_some,
    coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some, Divisor.coeff_principal,
    WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
  rcases Q.eq_infinity_or_existsUnique_eq_ofPrime with rfl | ⟨q, rfl, -⟩
  · -- at `O` the pole of `y` dominates
    have hc (c : F) : W.infinityPlace (algebraMap F W.FunctionField c) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c
    have h3 : (1 : ℤᵐ⁰) < WithZero.exp 3 := by decide
    have hlt : W.infinityPlace (algebraMap F W.FunctionField ℓ *
        (W.genericX - algebraMap F W.FunctionField x₁) + algebraMap F W.FunctionField y₁) <
        W.infinityPlace W.genericY := by
      rw [infinityPlace_genericY]
      refine W.infinityPlace.map_add_lt ?_ ((hc _).trans_lt h3)
      rw [map_mul]
      refine (mul_le_of_le_one_left' (hc ℓ)).trans_lt (W.infinityPlace.map_sub_lt ?_
        ((hc _).trans_lt h3))
      rw [infinityPlace_genericX]
      decide
    rw [WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      Place.ord_eq_iff_valuation_eq_exp_neg _ z.ne_zero, Place.valuation_infinity, hz,
      Valuation.map_sub_eq_of_lt_left _ hlt, infinityPlace_genericY]
    norm_num
  · have hfin := FiniteMultiplicity.of_prime_left (a := q.asIdeal) q.prime
      (mt Ideal.span_singleton_eq_bot.1 (CoordinateRing.YClass_ne_zero (W' := W)
        (linePolynomial x₁ y₁ ℓ)))
    have hI := CoordinateRing.YIdeal_linePolynomial_slope_eq_mul W h₁ h₂ hxy
    rw [CoordinateRing.YIdeal, ← hℓ] at hI
    rw [WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _).symm, hzr,
      Place.ord_ofPrime_algebraMap, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      Divisor.coeff_ofPoint_ofPrime_eq_multiplicity, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      hI, multiplicity_mul q.prime (hI ▸ hfin),
      multiplicity_mul q.prime (FiniteMultiplicity.mul_left (hI ▸ hfin))]
    simp only [CoordinateRing.pointPlace_asIdeal, addY, negY_negY, ← hℓ, Nat.cast_add, mul_zero,
      sub_zero]

/-- **The value of a linear function at a point**: at the place of the point `(x₀, y₀)`, the
function `a x + b y + c` agrees with the constant `a x₀ + b y₀ + c` to first order. -/
theorem valuation_pointPlace_linear_sub_lt_one {x y : F}
    (h : W.Equation x y) (a b c : F) :
    (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)).valuation
      (algebraMap F W.FunctionField a * W.genericX + algebraMap F W.FunctionField b * W.genericY +
        algebraMap F W.FunctionField c - algebraMap F W.FunctionField (a * x + b * y + c)) < 1 := by
  set P := Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)
  have hx := valuation_pointPlace_genericX_sub_lt_one W h
  have hy := valuation_pointPlace_genericY_sub_lt_one W h
  have hc (c : F) : P.valuation (algebraMap F W.FunctionField c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c
  rw [show algebraMap F W.FunctionField a * W.genericX + algebraMap F W.FunctionField b *
      W.genericY + algebraMap F W.FunctionField c -
        algebraMap F W.FunctionField (a * x + b * y + c) =
      algebraMap F W.FunctionField a * (W.genericX - algebraMap F W.FunctionField x) +
        algebraMap F W.FunctionField b * (W.genericY - algebraMap F W.FunctionField y) by
    simp only [map_add, map_mul]; ring]
  refine P.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (hc a)).trans_lt hx
  · exact (mul_le_of_le_one_left' (hc b)).trans_lt hy

end WeierstrassCurve.Affine
