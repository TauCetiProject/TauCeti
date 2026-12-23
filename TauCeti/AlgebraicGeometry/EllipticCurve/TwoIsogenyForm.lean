/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The Weierstrass curve `y² = x(x² + cx + d)`

This file defines the Weierstrass curve `E : y² = x(x² + cx + d)` over a commutative ring `R`.
When `E` is an elliptic curve over a field, `(0, 0)` is a point of order two, and the classical
two-isogeny with kernel `{O, (0, 0)}` goes from `E` to the member `Y² = X(X² - 2cX + c² - 4d)` of
the same family.

## Main definitions

* `WeierstrassCurve.twoIsogenyForm`: the Weierstrass curve `y² = x(x² + cx + d)`.

## Main results

* `WeierstrassCurve.equation_twoIsogenyForm_iff`: the affine points are the solutions of
  `y² = x(x² + cx + d)`.
* `WeierstrassCurve.twoIsogenyForm_Δ`: the discriminant is `16 d² (c² - 4d)`.
* `WeierstrassCurve.isElliptic_twoIsogenyForm_iff`: the curve is elliptic exactly when `2`, `d`
  and `c² - 4d` are units; then `Y² = X(X² - 2cX + c² - 4d)` is elliptic too.
* `WeierstrassCurve.nonsingular_twoIsogenyForm_zero_iff`: the point `(0, 0)` is nonsingular
  exactly when `d ≠ 0`.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The Weierstrass curve `y² = x(x² + cx + d)`, with `a₂ = c`, `a₄ = d` and
`a₁ = a₃ = a₆ = 0`. -/
def twoIsogenyForm (c d : R) : WeierstrassCurve R := ⟨0, c, 0, d, 0⟩

/-- The coefficient `a₁ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₁ (c d : R) : (twoIsogenyForm c d).a₁ = 0 :=
  (rfl)

/-- The coefficient `a₂ = c` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₂ (c d : R) : (twoIsogenyForm c d).a₂ = c :=
  (rfl)

/-- The coefficient `a₃ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₃ (c d : R) : (twoIsogenyForm c d).a₃ = 0 :=
  (rfl)

/-- The coefficient `a₄ = d` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₄ (c d : R) : (twoIsogenyForm c d).a₄ = d :=
  (rfl)

/-- The coefficient `a₆ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₆ (c d : R) : (twoIsogenyForm c d).a₆ = 0 :=
  (rfl)

/-- The affine points of `twoIsogenyForm c d` are the solutions of `y² = x(x² + cx + d)`. -/
theorem equation_twoIsogenyForm_iff (c d x y : R) :
    (twoIsogenyForm c d).toAffine.Equation x y ↔ y ^ 2 = x * (x ^ 2 + c * x + d) := by
  rw [Affine.equation_iff]
  simp only [twoIsogenyForm, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant of `y² = x(x² + cx + d)` is `16 d² (c² - 4d)`. -/
theorem twoIsogenyForm_Δ (c d : R) : (twoIsogenyForm c d).Δ = 16 * d ^ 2 * (c ^ 2 - 4 * d) := by
  rw [Δ]
  simp only [b₂, b₄, b₆, b₈, twoIsogenyForm]
  ring

variable {c d : R}

/-- The curve `y² = x(x² + cx + d)` is elliptic exactly when `2`, `d` and `c² - 4d` are units. -/
theorem isElliptic_twoIsogenyForm_iff :
    (twoIsogenyForm c d).IsElliptic ↔ IsUnit (2 : R) ∧ IsUnit d ∧ IsUnit (c ^ 2 - 4 * d) := by
  rw [isElliptic_iff, twoIsogenyForm_Δ, (by norm_num : (16 : R) = 2 ^ 4)]
  simp [IsUnit.mul_iff, and_assoc]

/-- If `y² = x(x² + cx + d)` is elliptic, so is `Y² = X(X² - 2cX + c² - 4d)`. -/
instance [(twoIsogenyForm c d).IsElliptic] :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).IsElliptic := by
  obtain ⟨h2, hd, hD⟩ := isElliptic_twoIsogenyForm_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  refine isElliptic_twoIsogenyForm_iff.2 ⟨h2, hD, ?_⟩
  rw [(by ring : (-2 * c) ^ 2 - 4 * (c ^ 2 - 4 * d) = 2 ^ 4 * d)]
  exact (h2.pow 4).mul hd

/-- The partial derivative in `y` of `y² - x(x² + cx + d)` vanishes at `(0, 0)`. -/
theorem twoIsogenyForm_evalEval_polynomialY_zero :
    (twoIsogenyForm c d).toAffine.polynomialY.evalEval 0 0 = 0 := by
  simp [Affine.evalEval_polynomialY]

/-- The value `-W_X(0, 0)` of `y² = x(x² + cx + d)` is `d`. -/
theorem twoIsogenyForm_neg_evalEval_polynomialX_zero :
    -(twoIsogenyForm c d).toAffine.polynomialX.evalEval 0 0 = d := by
  simp [Affine.evalEval_polynomialX_zero]

/-- The point `(0, 0)` of `y² = x(x² + cx + d)` is nonsingular exactly when `d ≠ 0`. -/
theorem nonsingular_twoIsogenyForm_zero_iff :
    (twoIsogenyForm c d).toAffine.Nonsingular 0 0 ↔ d ≠ 0 := by
  rw [Affine.nonsingular_iff, equation_twoIsogenyForm_iff]
  simp [eq_comm]

/-- The point `(0, 0)` of an elliptic curve `y² = x(x² + cx + d)` is nonsingular. -/
theorem nonsingular_twoIsogenyForm_zero [Nontrivial R] [(twoIsogenyForm c d).IsElliptic] :
    (twoIsogenyForm c d).toAffine.Nonsingular 0 0 :=
  nonsingular_twoIsogenyForm_zero_iff.2 (isElliptic_twoIsogenyForm_iff.1 ‹_›).2.1.ne_zero

end WeierstrassCurve
