/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Multiplying by a scalar element of the general linear group

Multiplying an element of `GL n R` by the scalar matrix `Matrix.GeneralLinearGroup.scalar n u` of
a unit `u` scales its underlying matrix by `u`: on the left over any semiring, and on the right
over a commutative semiring. Consequently it rescales the congruate `g M gᵀ` of a matrix `M` by `u²`
(`Matrix.GeneralLinearGroup.coe_scalar_mul_mul_mul_transpose`), and it does not change the
conjugate `g⁻¹ M g` (`Matrix.GeneralLinearGroup.mul_scalar_inv_mul_mul_mul_scalar`). On vectors,
`g` carries the action of the scalar multiple `u h` to `u` times the action of `g h g⁻¹`
(`Matrix.GeneralLinearGroup.mulVec_scalar_mul_mulVec`). The scalar matrix of a unit squaring to one
is an involution. As a linear automorphism of `n → R`, the scalar matrix of `u` is scalar
multiplication by `u` (`Matrix.GeneralLinearGroup.generalLinearEquiv_toLin_scalar`).

The determinant of the scalar matrix of `u ^ z` is `u ^ (n z)`, so a valuation with values in `ℤᵐ⁰`
takes the value `exp (n z a)` at it if it takes the value `exp a` at `u`
(`Matrix.GeneralLinearGroup.map_det_scalar_zpow`).

Every entry of a scalar matrix belongs to any zero-containing subset that contains the scalar.
-/

public section

open scoped WithZero

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The matrix underlying a scalar unit is the algebra map applied to its value. -/
theorem scalar_val_eq_algebraMap [CommSemiring R] (n : Type*) [Fintype n] [DecidableEq n]
    (c : Rˣ) : (scalar n c).val = algebraMap R (Matrix n n R) (c : R) := by
  rw [coe_scalar, Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]

/-- A zero-containing subset that contains the scalar also contains every matrix entry. -/
theorem coe_scalar_apply_mem {S : Type*} [Semiring R]
    [SetLike S R] [ZeroMemClass S R] {s : S} {a : Rˣ} (ha : (a : R) ∈ s) (i j : n) :
    (scalar n a : Matrix n n R) i j ∈ s := by
  rw [coe_scalar, Matrix.scalar_apply]
  exact Set.mem_matrix.1 ((Matrix.diagonal_mem_matrix_iff (zero_mem s)).2 fun _ ↦ ha) i j

/-- Left multiplication by the scalar matrix of `u` is scalar multiplication by `u`. -/
theorem coe_scalar_mul [Semiring R] (u : Rˣ) (g : GL n R) :
    ((scalar n u * g : GL n R) : Matrix n n R) = (u : R) • (g : Matrix n n R) := by
  rw [Units.val_mul, coe_scalar, scalar_apply, smul_eq_diagonal_mul]

/-- Right multiplication by the scalar matrix of `u` is scalar multiplication by `u`. -/
theorem coe_mul_scalar [CommSemiring R] (g : GL n R) (u : Rˣ) :
    ((g * scalar n u : GL n R) : Matrix n n R) = (u : R) • (g : Matrix n n R) := by
  rw [Units.val_mul, coe_scalar, scalar_apply, smul_eq_mul_diagonal]

/-- Multiplication by `g` carries the action of the scalar multiple `u h` to `u` times the action of
the conjugate `g h g⁻¹`. -/
theorem mulVec_scalar_mul_mulVec [CommSemiring R] (g h : GL n R) (u : Rˣ) (v : n → R) :
    (g : Matrix n n R) *ᵥ (((scalar n u * h : GL n R) : Matrix n n R) *ᵥ v) =
      (u : R) • (((g * h * g⁻¹ : GL n R) : Matrix n n R) *ᵥ ((g : Matrix n n R) *ᵥ v)) := by
  rw [coe_scalar_mul, smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
    ← Units.val_mul, inv_mul_cancel_right]

/-- The scalar matrix of a unit squaring to one is its own inverse. -/
theorem scalar_mul_scalar_eq_one_of_sq_eq_one [Semiring R] {u : Rˣ} (hu : u ^ 2 = 1) :
    scalar n u * scalar n u = 1 := by
  rw [← map_mul, ← sq, hu, map_one]

/-- Multiplying twice on the left by the scalar matrix of a unit squaring to one is the
identity. -/
theorem scalar_mul_cancel_left_of_sq_eq_one [Semiring R] {u : Rˣ} (hu : u ^ 2 = 1)
    (g : GL n R) : scalar n u * (scalar n u * g) = g := by
  rw [← mul_assoc, scalar_mul_scalar_eq_one_of_sq_eq_one hu, one_mul]

/-- Left multiplication of `g` by the scalar matrix of `u` rescales the congruate `g M gᵀ` by
`u²`. -/
theorem coe_scalar_mul_mul_mul_transpose [CommSemiring R] (u : Rˣ) (g : GL n R)
    (M : Matrix n n R) :
    ((scalar n u * g : GL n R) : Matrix n n R) * M * ((scalar n u * g : GL n R) : Matrix n n R)ᵀ =
      (u : R) ^ 2 • ((g : Matrix n n R) * M * (g : Matrix n n R)ᵀ) := by
  rw [coe_scalar_mul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]

/-- The linear automorphism of `n → R` given by the scalar matrix of a unit `u` is scalar
multiplication by `u`. -/
@[simp]
theorem generalLinearEquiv_toLin_scalar [CommRing R] (u : Rˣ) :
    LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R) (toLin (scalar n u)) =
      LinearEquiv.smulOfUnit u := by
  ext v i
  simp [coe_scalar, Matrix.scalar, Matrix.mulVec_diagonal, LinearEquiv.smulOfUnit,
    Units.smul_def]

/-- Right multiplication of `g` by the scalar matrix of `u` does not change the conjugate
`g⁻¹ M g`. -/
theorem mul_scalar_inv_mul_mul_mul_scalar [CommRing R] (g M : GL n R) (u : Rˣ) :
    (g * scalar n u)⁻¹ * M * (g * scalar n u) = g⁻¹ * M * g := by
  calc (g * scalar n u)⁻¹ * M * (g * scalar n u)
      = (scalar n u)⁻¹ * (g⁻¹ * M * g * scalar n u) := by group
    _ = g⁻¹ * M * g := by rw [← scalar_commute, inv_mul_cancel_left]

/-- Let `f` be multiplicative with values in `ℤᵐ⁰`, for example a valuation, and let `f(u) = exp a`.
Then the determinant of the scalar matrix of `u ^ z` of size `n` has the value `exp (n z a)`. -/
theorem map_det_scalar_zpow [CommRing R] {F : Type*} [FunLike F R ℤᵐ⁰] [MonoidHomClass F R ℤᵐ⁰]
    {f : F} {u : Rˣ} {a : ℤ} (hu : f (u : R) = WithZero.exp a) (z : ℤ) :
    f (det (scalar n (u ^ z)) : R) = WithZero.exp (Fintype.card n * z * a) := by
  have h (k : ℤ) : f ((u ^ k : Rˣ) : R) = WithZero.exp (k * a) := by
    have := congrArg Units.val (map_zpow (Units.map (f : R →* ℤᵐ⁰)) u k)
    rw [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at this
    simpa [hu, ← WithZero.exp_zsmul] using this
  rw [det_scalar, ← zpow_natCast, ← zpow_mul, h, mul_comm z]

end Matrix.GeneralLinearGroup
