/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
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
* `WeierstrassCurve.two_nsmul_gammaOneThreeForm_zero`: `2 • (0, 0) = (0, -a₃)`.
* `WeierstrassCurve.addOrderOf_gammaOneThreeForm_zero`: `(0, 0)` has order `3`.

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

/-- The point `(0, -a₃)` lies on `Y² + a₁XY + a₃Y = X³`. -/
theorem equation_gammaOneThreeForm_zero_neg (a₃ : R) :
    (gammaOneThreeForm a₁ a₃).toAffine.Equation 0 (-a₃) := by
  rw [Affine.equation_iff]
  simp only [gammaOneThreeForm_a₁, gammaOneThreeForm_a₂, gammaOneThreeForm_a₃,
    gammaOneThreeForm_a₄, gammaOneThreeForm_a₆]
  ring

/-- The point `(0, -a₃)` of `Y² + a₁XY + a₃Y = X³` is nonsingular when `a₃ ≠ 0`. -/
theorem nonsingular_gammaOneThreeForm_zero_neg (ha₃ : a₃ ≠ 0) :
    (gammaOneThreeForm a₁ a₃).toAffine.Nonsingular 0 (-a₃) :=
  ⟨equation_gammaOneThreeForm_zero_neg a₁ a₃, .inr fun h ↦ ha₃ <| by
    rw [Affine.evalEval_polynomialY, gammaOneThreeForm_a₁, gammaOneThreeForm_a₃] at h
    linear_combination -h⟩

end CommRing

section Field

variable {F : Type*} [Field F] [DecidableEq F] (a₁ : F) {a₃ : F} (ha₃ : a₃ ≠ 0)

omit [DecidableEq F] in
/-- The negative of `(0, 0)` on `Y² + a₁XY + a₃Y = X³` is `(0, -a₃)`. -/
theorem neg_gammaOneThreeForm_zero :
    -(Affine.Point.some _ _ (nonsingular_gammaOneThreeForm_zero a₁ ha₃)) =
      .some _ _ (nonsingular_gammaOneThreeForm_zero_neg a₁ ha₃) := by
  simp [Affine.negY]

/-- On `Y² + a₁XY + a₃Y = X³`, the tangent at `(0, 0)` is the flex tangent `Y = 0`, so
`2 • (0, 0) = (0, -a₃) = -(0, 0)`. -/
theorem two_nsmul_gammaOneThreeForm_zero :
    2 • Affine.Point.some _ _ (nonsingular_gammaOneThreeForm_zero a₁ ha₃) =
      .some _ _ (nonsingular_gammaOneThreeForm_zero_neg a₁ ha₃) := by
  have hy : (0 : F) ≠ (gammaOneThreeForm a₁ a₃).toAffine.negY 0 0 := by
    simpa [Affine.negY, eq_comm] using ha₃
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy, Affine.Point.some.injEq]
  constructor <;>
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, Affine.slope_of_Y_ne rfl hy]

/-- On `Y² + a₁XY + a₃Y = X³` with `a₃ ≠ 0`, the point `(0, 0)` has order `3`. -/
theorem addOrderOf_gammaOneThreeForm_zero :
    addOrderOf (Affine.Point.some _ _ (nonsingular_gammaOneThreeForm_zero a₁ ha₃)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine addOrderOf_eq_prime ?_ (Affine.Point.some_ne_zero _)
  rw [(by norm_num : (3 : ℕ) = 2 + 1), add_nsmul, one_nsmul,
    two_nsmul_gammaOneThreeForm_zero a₁ ha₃, ← neg_gammaOneThreeForm_zero a₁ ha₃, neg_add_cancel]

end Field

end WeierstrassCurve
