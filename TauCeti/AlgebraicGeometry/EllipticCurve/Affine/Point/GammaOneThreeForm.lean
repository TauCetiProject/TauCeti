/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.GammaOneThreeForm

/-!
# The point of order three on `Y² + a₁XY + a₃Y = X³`

On the curve `Y² + a₁XY + a₃Y = X³` (`WeierstrassCurve.gammaOneThreeForm a₁ a₃`) the point
`(0, 0)` is nonsingular as soon as `a₃ ≠ 0`, since the partial derivative in `Y` there is `a₃`.
Its tangent line is `Y = 0`, which meets the curve only at `(0, 0)`, so `(0, 0)` is a flex:
over a field, `2 • (0, 0) = (0, -a₃) = -(0, 0)` and `(0, 0)` has exact order `3`. This holds in
every characteristic, whether or not the curve is elliptic.

For example `Y² + Y = X³` (`a₁ = 0`, `a₃ = 1`, of discriminant `-27`) is an elliptic curve over
`ℚ` with the rational point `(0, 0)` of order `3`.

## Main results

* `WeierstrassCurve.nonsingular_gammaOneThreeForm_zero`: `(0, 0)` is a nonsingular point of
  `Y² + a₁XY + a₃Y = X³` when `a₃ ≠ 0`.
* `WeierstrassCurve.addOrderOf_gammaOneThreeForm_zero`: `(0, 0)` has order `3`, by the
  division-polynomial criterion `WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], §III.2 (the chord and
  tangent group law).
-/

public section

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (a₁ : R) {a₃ : R}

/-- The point `(0, 0)` lies on `Y² + a₁XY + a₃Y = X³`. -/
theorem equation_gammaOneThreeForm_zero (a₃ : R) :
    (gammaOneThreeForm a₁ a₃).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (gammaOneThreeForm_a₆ a₁ a₃)

/-- The point `(0, 0)` of `Y² + a₁XY + a₃Y = X³` is nonsingular when `a₃ ≠ 0`. -/
theorem nonsingular_gammaOneThreeForm_zero (ha₃ : a₃ ≠ 0) :
    (gammaOneThreeForm a₁ a₃).toAffine.Nonsingular 0 0 :=
  Affine.nonsingular_zero.mpr ⟨gammaOneThreeForm_a₆ a₁ a₃, .inl (by simpa using ha₃)⟩

end CommRing

section Field

variable {F : Type*} [Field F] [DecidableEq F] (a₁ : F) {a₃ : F} (ha₃ : a₃ ≠ 0)

/-- On `Y² + a₁XY + a₃Y = X³` with `a₃ ≠ 0`, the point `(0, 0)` has order `3`: the third division
polynomial `Ψ₃` vanishes at `x = 0`, since its constant term `b₈` is zero on this form. -/
@[simp]
theorem addOrderOf_gammaOneThreeForm_zero :
    addOrderOf (Affine.Point.some _ _ (nonsingular_gammaOneThreeForm_zero a₁ ha₃)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine addOrderOf_eq_prime ((eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ _).mp ?_)
    (Affine.Point.some_ne_zero _)
  simp [Ψ₃, b₈]

end Field

end WeierstrassCurve
