/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The Fourier monomials as invertible loops in an algebra

Let `A` be a complex topological algebra. The loop `zⁿ = fourier n`, with values in the scalars
of `A`, is a unit of the algebra `C(AddCircle T, A)` of continuous loops in `A`, with inverse
`z⁻ⁿ`. This file defines the unit `AddCircle.fourierUnit A n` and shows that it is the `n`-th
power of `AddCircle.fourierUnit A 1`. On the unit circle of `ℂ` in place of `AddCircle T`, the loop
`z` is the coordinate function, a unit of `C(S¹, ℂ)` (`TauCeti.circleCoordinateUnit`).

## Main definitions

* `AddCircle.fourierUnit`: the invertible loop `zⁿ`, with values in the scalars of `A`.
* `TauCeti.circleCoordinateUnit`: the coordinate function `z` as a unit of `C(S¹, ℂ)`.

## Main statements

* `AddCircle.fourierUnit_apply`, `AddCircle.fourierUnit_inv_apply`: the values of the loop and of
  its inverse.
* `AddCircle.fourierUnit_add`, `AddCircle.fourierUnit_neg`: `zᵐ⁺ⁿ = zᵐ zⁿ` and `z⁻ⁿ = (zⁿ)⁻¹`.
* `AddCircle.fourierUnit_one_pow`, `AddCircle.fourierUnit_one_zpow`: `zⁿ` is a power of `z`.
-/

public section

namespace AddCircle

variable {T : ℝ} {A : Type*} [Semiring A] [TopologicalSpace A] [ContinuousMul A] [Algebra ℂ A]
  [ContinuousSMul ℂ A]

/-- The product of the scalar loops `zᵐ` and `zⁿ` is `zᵐ⁺ⁿ`. -/
private theorem fourier_smul_one_mul_fourier_smul_one (m n : ℤ) :
    (fourier (T := T) m • (1 : C(AddCircle T, A))) * (fourier (T := T) n • 1) =
      fourier (T := T) (m + n) • 1 :=
  ContinuousMap.ext fun x ↦ by
    simp only [mul_apply, ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, fourier_add, one_mul]

variable (A) in
/-- The invertible loop `zⁿ = fourier n`, as a loop in the scalars of the algebra `A`. -/
noncomputable def fourierUnit (n : ℤ) : C(AddCircle T, A)ˣ where
  val := fourier n • 1
  inv := fourier (-n) • 1
  val_inv := by
    rw [fourier_smul_one_mul_fourier_smul_one, add_neg_cancel]
    ext x
    simp
  inv_val := by
    rw [fourier_smul_one_mul_fourier_smul_one, neg_add_cancel]
    ext x
    simp

/-- The underlying loop of `fourierUnit A n` is the scalar loop `zⁿ`. -/
theorem coe_fourierUnit (n : ℤ) :
    (fourierUnit A n : C(AddCircle T, A)ˣ).val = fourier (T := T) n • 1 :=
  (rfl)

@[simp]
theorem fourierUnit_apply (n : ℤ) (x : AddCircle T) :
    (fourierUnit A n : C(AddCircle T, A)ˣ).val x = fourier n x • 1 :=
  (rfl)

/-- The value of the inverse of the loop `zⁿ`. -/
@[simp]
theorem fourierUnit_inv_apply (n : ℤ) (x : AddCircle T) :
    ((fourierUnit A n)⁻¹ : C(AddCircle T, A)ˣ).val x = fourier (-n) x • 1 :=
  (rfl)

@[simp]
theorem fourierUnit_zero : fourierUnit A (T := T) 0 = 1 :=
  Units.ext <| ContinuousMap.ext fun x ↦ by simp

theorem fourierUnit_add (m n : ℤ) :
    fourierUnit A (T := T) (m + n) = fourierUnit A m * fourierUnit A n :=
  Units.ext <| by
    rw [Units.val_mul, coe_fourierUnit, coe_fourierUnit, coe_fourierUnit,
      fourier_smul_one_mul_fourier_smul_one]

@[simp]
theorem fourierUnit_one_pow (k : ℕ) : fourierUnit A (T := T) 1 ^ k = fourierUnit A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourierUnit_add]

/-- The inverse of the loop `zⁿ` is `z⁻ⁿ`. -/
@[simp]
theorem fourierUnit_neg (n : ℤ) : fourierUnit A (T := T) (-n) = (fourierUnit A n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← fourierUnit_add, neg_add_cancel, fourierUnit_zero]

@[simp]
theorem fourierUnit_one_zpow (n : ℤ) : fourierUnit A (T := T) 1 ^ n = fourierUnit A n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

end AddCircle

namespace TauCeti

/-- The coordinate function `z ↦ z` of the circle, as an invertible continuous function. -/
noncomputable def circleCoordinateUnit : C(Circle, ℂ)ˣ :=
  Unitary.toUnits ⟨Circle.coordinate, Circle.coordinate_mem_unitary⟩

/-- The underlying function of the unit `z` is the coordinate function. -/
@[simp] theorem coe_circleCoordinateUnit :
    (circleCoordinateUnit : C(Circle, ℂ)) = Circle.coordinate :=
  (rfl)

end TauCeti
