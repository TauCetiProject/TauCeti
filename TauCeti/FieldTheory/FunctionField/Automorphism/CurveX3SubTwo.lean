/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# The curve `y² = x³ - 2`: infinitely many automorphisms in genus one

The elliptic curve `E : y² = x³ - 2` over `ℚ` has the rational point `P = (3, 5)`, and `P` has
infinite order: by the Nagell–Lutz theorem a rational torsion point `(x₀, y₀)` of `E` has integral
coordinates with `y₀ = 0` or `y₀² ∣ 4 · 0³ + 27 · (-2)² = 108`, and `5² = 25` does not divide
`108`. So `E(ℚ)` is infinite, and the translations by the multiples `nP` are pairwise distinct
`ℚ`-automorphisms of the function field `ℚ(E)`
(`WeierstrassCurve.Affine.infinite_algEquiv_iff`).

The field `ℚ(E)` has genus one and exact constant field `ℚ`
(`WeierstrassCurve.Affine.genus_functionField`,
`WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField`), and it keeps genus one over every
algebraic extension of `ℚ`, in particular over an algebraic closure of `ℚ`
(`WeierstrassCurve.genus_eq_one_of_constantCompositum_eq_top`). This is the example showing that in
Rosenlicht's finiteness theorem for the automorphism group of a function field `F / k` of genus
`g`, the hypothesis `g ≥ 2` cannot be weakened to positivity of the genus of `F · K / K` for an
algebraic closure `K` of `k`: here that genus is `1 > 0`, the constants are exact, and the
automorphism group is infinite. The companion fact over an algebraically closed field, that a
function field of genus one has infinitely many automorphisms, is
`TauCeti.infinite_algEquiv_of_genus_eq_one`.

## Main results

* `TauCeti.CurveX3SubTwo.nonsingular_three_five`: `(3, 5)` is a nonsingular point of `E`.
* `TauCeti.CurveX3SubTwo.not_isOfFinAddOrder_point`: the point `(3, 5)` has infinite order.
* `TauCeti.CurveX3SubTwo.infinite_algEquiv`: `ℚ(E)` has infinitely many `ℚ`-automorphisms.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3 and VIII.7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Exercise 6.14.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.CurveX3SubTwo

/-- The curve `y² = x³ - 2` is elliptic over `ℚ`: its discriminant is `-16 · 108`. -/
instance isElliptic : (shortCurve (0 : ℚ) (-2)).IsElliptic :=
  isElliptic_shortCurve_zero (by norm_num)

/-- `(3, 5)` is a nonsingular point of `y² = x³ - 2`: `5² = 3³ - 2`, and `2 · 5 ≠ 0`. -/
theorem nonsingular_three_five : (shortCurve (0 : ℚ) (-2)).toAffine.Nonsingular 3 5 := by
  rw [nonsingular_iff, shortCurve_equation_iff]
  norm_num

/-- The rational point `(3, 5)` of `y² = x³ - 2`. -/
def point : (shortCurve (0 : ℚ) (-2)).toAffine.Point :=
  .some 3 5 nonsingular_three_five

/-- `point` is the point `(3, 5)`. -/
@[simp]
theorem point_def : point = .some 3 5 nonsingular_three_five := (rfl)

/-- **The point `(3, 5)` of `y² = x³ - 2` has infinite order.** By the Nagell–Lutz theorem a
torsion point with `y`-coordinate `5` would have `5² ∣ 4 · 0³ + 27 · (-2)² = 108`. -/
theorem not_isOfFinAddOrder_point : ¬IsOfFinAddOrder point := by
  -- Nagell–Lutz is stated on the base change of the integral model, which equals the curve.
  suffices h : ∀ {W : WeierstrassCurve ℚ}, (shortCurve (0 : ℤ) (-2)).baseChange ℚ = W →
      ∀ h : W.toAffine.Nonsingular 3 5, ¬IsOfFinAddOrder (Point.some _ _ h) from
    h (by simp) nonsingular_three_five
  rintro W rfl h htor
  obtain ⟨x₀, y₀, -, hy, hdvd⟩ := lutz_nagell_sharp 0 (-2) h htor
  obtain rfl : y₀ = 5 := by exact_mod_cast hy
  norm_num at hdvd

/-- **The function field of `y² = x³ - 2` has infinitely many `ℚ`-automorphisms**: the
translations by the multiples of the point `(3, 5)` of infinite order. The field has genus one
(`WeierstrassCurve.Affine.genus_functionField`) and exact constant field `ℚ`
(`WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField`). -/
theorem infinite_algEquiv :
    Infinite ((shortCurve (0 : ℚ) (-2)).toAffine.FunctionField ≃ₐ[ℚ]
      (shortCurve (0 : ℚ) (-2)).toAffine.FunctionField) :=
  (infinite_algEquiv_iff _).2 <|
    Infinite.of_injective _ (injective_zsmul_iff_not_isOfFinAddOrder.2 not_isOfFinAddOrder_point)

end TauCeti.CurveX3SubTwo
