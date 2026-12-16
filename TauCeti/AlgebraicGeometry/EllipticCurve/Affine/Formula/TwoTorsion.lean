/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula

/-!
# Points of order two on the Weierstrass equation

Let `W` be a Weierstrass curve over a field `F`, and let `T = (e, t)` be a solution of the
Weierstrass equation at which `ψ₂(e, t) = 2t + a₁e + a₃` vanishes, so that `T` is its own negative.
Write

`c_T = -W_X(e, t) = 3e² + 2a₂e + a₄ - a₁t`

for the value at `T` of minus the partial derivative of the Weierstrass polynomial in `X`. It is
nonzero when `T` is nonsingular, since the other partial derivative `ψ₂(e, t)` vanishes; when the
equation is `y² = (x - e)(x - e')(x - e'')`, it is `(e - e')(e - e'')`.

This file records the facts about such solutions that do not involve the group law, valid in every
characteristic. At every pair `(x, y)` the `y`-coordinates of the point and of its negative differ
by `ψ₂(x, y)`, so `ψ₂` vanishes exactly at the points that are their own negatives. Moreover
`(e, t)` is the only solution over `e`, and two of them `T = (e, t)` and `T₀ = (e₀, t₀)` with
`e₀ ≠ e` have `c_T + c_{T₀} = (e - e₀)²`. The identity for `y - negY x y` and the characterization
of `ψ₂ = 0` hold over any commutative ring, uniqueness over `e` holds over any reduced commutative
ring, and the injectivity of `y ↦ y - negY x y` (when `2 ≠ 0`) and the identity for
`c_T + c_{T₀}` hold over any commutative ring without zero divisors.
The formulas for translation by a point of order two are in
`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion`.

## Main results

* `WeierstrassCurve.Affine.sub_negY`: `y - negY x y = ψ₂(x, y)`.
* `WeierstrassCurve.Affine.evalEval_polynomialY_eq_zero_iff`: `ψ₂(x, y) = 0` exactly when
  `y = negY x y`.
* `WeierstrassCurve.Affine.sub_negY_injective`: when `2 ≠ 0` and there are no zero divisors,
  `y ↦ y - negY x y` is injective.
* `WeierstrassCurve.Affine.Y_eq_of_evalEval_polynomialY_eq_zero`: if `ψ₂(e, t) = 0`, the only
  solution over `e` is `(e, t)`.
* `WeierstrassCurve.Affine.evalEval_polynomialX_add_evalEval_polynomialX`: for two distinct
  points of order two, `c_T + c_{T₀} = (e - e₀)²`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1.4.
-/

public section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- **The `y`-coordinates of a point and of its negative differ by `ψ₂`**:
`y - negY x y = ψ₂(x, y)`. -/
theorem sub_negY (W : Affine R) (x y : R) : y - W.negY x y = W.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY, negY]
  ring

variable {W : Affine R} {e t x y : R}

/-- **`ψ₂` vanishes exactly at the points that are their own negatives**:
`ψ₂(x, y) = 0 ↔ y = negY x y`. -/
theorem evalEval_polynomialY_eq_zero_iff : W.polynomialY.evalEval x y = 0 ↔ y = W.negY x y := by
  rw [← W.sub_negY, sub_eq_zero]

/-- **The vertical gap determines the `y`-coordinate**: when `2 ≠ 0` and `R` has no zero divisors,
`y ↦ y - negY x y` is injective, since it is `y ↦ 2y + a₁x + a₃`. -/
theorem sub_negY_injective [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) (x : R) :
    Function.Injective fun y ↦ y - W.negY x y := by
  intro y₁ y₂ h
  simp only [negY] at h
  exact mul_left_cancel₀ h2 (by linear_combination h)

/-- **The only point over a point of order two is itself**: if `ψ₂(e, t) = 0` and `(e, t₀)` lies
on the curve, then `t₀ = t`. -/
theorem Y_eq_of_evalEval_polynomialY_eq_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) {t₀ : R} (hT₀ : W.Equation e t₀) : t₀ = t := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ
  refine sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 2) ?_)
  linear_combination hT₀ - hT - (t₀ - t) * hψ

/-- **A point with `ψ₂ ≠ 0` does not lie over a point of order two**: if `ψ₂(e, t) = 0` and
`ψ₂(x, y) ≠ 0`, then `x ≠ e`, since the only point over `e` is `(e, t)`. -/
theorem X_ne_of_evalEval_polynomialY_ne_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Equation x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) : x ≠ e := by
  rintro rfl
  obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT hψ h
  exact hy hψ

/-- **Two distinct points of order two**: if `(e, t)` and `(e₀, t₀)` both have `ψ₂ = 0` and
`e₀ ≠ e`, then `W_X(e, t) + W_X(e₀, t₀) = -(e - e₀)²`, that is `c_T + c_{T₀} = (e - e₀)²`. When the
equation is `y² = (x - e)(x - e₀)(x - e'')`, this is
`(e - e₀)(e - e'') + (e₀ - e)(e₀ - e'') = (e - e₀)²`. -/
theorem evalEval_polynomialX_add_evalEval_polynomialX [NoZeroDivisors R] {e₀ t₀ : R}
    (hT : W.Equation e t) (hψ : W.polynomialY.evalEval e t = 0) (hT₀ : W.Equation e₀ t₀)
    (hψ₀ : W.polynomialY.evalEval e₀ t₀ = 0) (he : e₀ ≠ e) :
    W.polynomialX.evalEval e t + W.polynomialX.evalEval e₀ t₀ = -(e - e₀) ^ 2 := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ hψ₀
  rw [evalEval_polynomialX, evalEval_polynomialX]
  apply mul_left_cancel₀ (sub_ne_zero.2 he)
  linear_combination 2 * hT₀ - 2 * hT - (t₀ - t) * hψ - (t₀ - t) * hψ₀

end WeierstrassCurve.Affine
