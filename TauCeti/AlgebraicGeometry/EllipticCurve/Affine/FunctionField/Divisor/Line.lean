/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
-- Proof-only: the divisor of a prime of the coordinate ring, in terms of multiplicities.
import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
-- Proof-only: a principal divisor has degree zero.
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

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
  factorisation into three maximal ideals
  (`WeierstrassCurve.Affine.CoordinateRing.YIdeal_linePolynomial_slope_eq_mul`); at `O` the function
  `y` has a triple pole.

The points in which a line meets the curve need not be rational. The divisor of any polynomial
function, such as the equation of a line, is determined by enough of its zeros, of any degree: the
number of its zeros, counted with degree and multiplicity, is the order of its pole at `O`. This
needs no ellipticity.

## Main results

* `WeierstrassCurve.Affine.principal_eq_sum_ofPoint_sub`: the divisor of a polynomial function with
  a pole of order `n` at infinity is `∑ (Q) - n(O)` as soon as the `Q` are distinct zeros of total
  degree at least `n`.
* `WeierstrassCurve.Affine.principal_eq_of_eq_genericX_sub_algebraMap`: the divisor of `x - x₀`.
* `WeierstrassCurve.Affine.principal_eq_of_eq_genericY_sub_line`: the divisor of
  `y - (ℓ (x - x₁) + y₁)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 and III.3.4.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain Polynomial
open scoped WithZero

variable {F : Type*} [Field F]

section PolynomialFunction

variable {W : WeierstrassCurve.Affine F}

/-- **The divisor of a polynomial function from enough of its zeros**: if `z` is given by an element
of the coordinate ring, has a pole of order `n` at infinity, and vanishes at distinct places of
total degree at least `n`, then these places are all its zeros, they are simple, and
`div z = ∑ (Q) - n(O)`. -/
theorem principal_eq_sum_ofPoint_sub {z : W.FunctionFieldˣ} {r : W.CoordinateRing}
    (hr : (z : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField r) {n : ℕ}
    (hn : (Place.infinity W).ord (z : W.FunctionField) = -(n : ℤ))
    (S : Finset (Place F W.FunctionField)) (hS : ∀ Q ∈ S, 0 < Q.ord (z : W.FunctionField))
    (hdeg : n ≤ ∑ Q ∈ S, Q.degree) :
    Divisor.principal W.isFunctionField z =
      ∑ Q ∈ S, WeilDivisor.ofPoint Q -
        (n : ℤ) • WeilDivisor.ofPoint (Place.infinity W) := by
  classical
  set D := ∑ Q ∈ S, WeilDivisor.ofPoint Q -
    (n : ℤ) • WeilDivisor.ofPoint (Place.infinity W)
  have hD (Q : Place F W.FunctionField) : D.coeff Q =
      (if Q ∈ S then 1 else 0) - n * if Q = Place.infinity W then 1 else 0 := by
    have := WeilDivisor.coeff_sum_ofPoint {Place.infinity W} Q
    rw [Finset.sum_singleton] at this
    simp [D, this]
  have hle : D ≤ Divisor.principal W.isFunctionField z := WeilDivisor.le_iff.2 fun Q ↦ by
    rw [hD, Divisor.coeff_principal]
    have hSQ := hS Q
    rcases eq_or_ne Q (Place.infinity W) with rfl | hQ
    · split_ifs with h <;> grind
    · have hreg := Place.valuation_algebraMap_le_one_of_ne_infinity hQ r
      rw [← hr, ← Place.mem_integers_iff, Place.mem_integers_iff_ord_nonneg] at hreg
      split_ifs with h <;> grind
  have hdegD : Divisor.degree D = (∑ Q ∈ S, Q.degree : ℕ) - (n : ℤ) := by
    simp [D, map_sum]
  refine (Divisor.eq_of_le_of_degree_eq W.isFunctionField hle (le_antisymm
    (Divisor.degree_le_of_le hle) ?_)).symm
  rw [Divisor.degree_principal, hdegD]
  omega

end PolynomialFunction

variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]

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
  · rw [WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _),
      Place.ord_infinity_genericX_sub_algebraMap]
    norm_num
  · -- the ideal of `x - x₀` is the product of the ideals of `P` and `-P`
    rw [WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _).symm, ← algebraMap_XClass,
      Place.ord_ofPrime_algebraMap, ← CoordinateRing.XIdeal, ← CoordinateRing.XYIdeal_neg_mul h,
      multiplicity_mul q.prime, Nat.cast_add, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      Divisor.coeff_ofPoint_ofPrime_eq_multiplicity]
    · simp [add_comm]
    · rw [CoordinateRing.XYIdeal_neg_mul h, CoordinateRing.XIdeal]
      exact FiniteMultiplicity.of_prime_left q.prime
        (mt Ideal.span_singleton_eq_bot.1 (CoordinateRing.XClass_ne_zero x))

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
      rw [map_mul, infinityPlace_genericX_sub_algebraMap]
      exact (mul_le_of_le_one_left' (hc ℓ)).trans_lt (by decide)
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
    have hI := CoordinateRing.YIdeal_linePolynomial_slope_eq_mul h₁ h₂ hxy
    rw [CoordinateRing.YIdeal, ← hℓ] at hI
    rw [WeilDivisor.coeff_ofPoint_of_ne (Place.infinity_ne_ofPrime _).symm, hzr,
      Place.ord_ofPrime_algebraMap, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      Divisor.coeff_ofPoint_ofPrime_eq_multiplicity, Divisor.coeff_ofPoint_ofPrime_eq_multiplicity,
      hI, multiplicity_mul q.prime (hI ▸ hfin),
      multiplicity_mul q.prime (FiniteMultiplicity.mul_left (hI ▸ hfin))]
    simp only [CoordinateRing.pointPlace_asIdeal, addY, negY_negY, ← hℓ, Nat.cast_add, mul_zero,
      sub_zero]

end WeierstrassCurve.Affine
