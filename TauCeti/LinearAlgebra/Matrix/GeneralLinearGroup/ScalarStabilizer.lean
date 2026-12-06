/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Scalar stabilizers of invertible matrices

For a scalar `a`, the stabilizer of the scalar matrix `a • 1` in `GL n R` consists of the matrices
`Y` satisfying `a • Y = a • 1`. Over a commutative ring, this says `Y` reduces to `1` modulo the
annihilator of `a`.
Such matrices preserve the right side of any matrix equation whose right side is scaled by `a`.
-/

public section

namespace Matrix

/-- The product of two matrices annihilated by a scalar is zero when the product of
any two elements annihilated by that scalar is zero. -/
theorem mul_eq_zero_of_smul_eq_zero {R p q s : Type*} [Mul R] [AddCommMonoid R]
    [Fintype q] {varpi : R}
    (h_ann : ∀ {x y : R}, varpi * x = 0 → varpi * y = 0 → x * y = 0)
    {X : Matrix p q R} {Y : Matrix q s R} (hX : varpi • X = 0) (hY : varpi • Y = 0) :
    X * Y = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply h_ann
  · simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using congrFun₂ hX i j
  · simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using congrFun₂ hY j k

end Matrix

namespace Matrix.GeneralLinearGroup

variable {R m : Type*} [CommSemiring R] (n : Type*) [Fintype n] [DecidableEq n]

/-- The subgroup fixing the scalar matrix `a • 1`. -/
def scalarStabilizer (a : R) : Subgroup (GL n R) :=
  MulAction.stabilizer (GL n R) (a • (1 : Matrix n n R))

/-- An invertible matrix fixes `a • 1` exactly when scaling it by `a` yields `a • 1`. -/
@[simp]
theorem mem_scalarStabilizer_iff (a : R) (Y : GL n R) :
    Y ∈ scalarStabilizer n a ↔ a • (Y : Matrix n n R) = a • 1 := by
  simp [scalarStabilizer, MulAction.mem_stabilizer_iff, Units.smul_def]

/-- Right multiplication by a scalar stabilizer element preserves a scaled equation. -/
theorem mul_scalarStabilizer_eq_smul_iff {n : Type*} [Fintype n] [DecidableEq n] (a : R)
    (A B : Matrix m n R) (Y : scalarStabilizer n a) :
    A * ((Y : GL n R) : Matrix n n R) = a • B ↔ A = a • B := by
  have hY := (mem_scalarStabilizer_iff n a Y).1 Y.property
  have h_fix : a • B * ((Y : GL n R) : Matrix n n R) = a • B := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one] using
      congrArg (B * ·) hY
  constructor
  · intro h
    have h_cancel (X : Matrix m n R) :
        X * ((Y : GL n R) : Matrix n n R) * ((Y : GL n R)⁻¹).val = X := by
      simp [Matrix.mul_assoc, ← Units.val_mul]
    rw [← h_fix] at h
    simpa only [h_cancel] using congrArg (fun X ↦ X * ((Y : GL n R)⁻¹).val) h
  · rintro rfl
    exact h_fix

/-- If a scalar annihilates `Y` and `1 - Y` is a unit, then `1 - Y` is the inverse of an
element of its scalar stabilizer. -/
theorem exists_scalarStabilizer_inv_eq_one_sub {R r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {varpi : R} {Y : Matrix r r R} (hY : varpi • Y = 0)
    (h_unit : IsUnit (1 - Y)) :
    ∃ A : scalarStabilizer r varpi,
      (((A⁻¹ : scalarStabilizer r varpi) : GL r R) : Matrix r r R) = 1 - Y := by
  obtain ⟨A, hA⟩ := h_unit
  refine ⟨⟨A, ?_⟩⁻¹, ?_⟩
  · exact (mem_scalarStabilizer_iff r varpi A).2 (by simp [hA, smul_sub, hY])
  · simp [hA]

end Matrix.GeneralLinearGroup
