/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Congruence subgroups of invertible matrices defined by a scalar

For a scalar `a`, the stabilizer of the scalar matrix `a • 1` in `GL n R` consists of the matrices
`Y` satisfying `a • Y = a • 1`. Over a commutative ring, this says `Y` reduces to `1` modulo the
annihilator of `a`.
Such matrices preserve the right side of any matrix equation whose right side is scaled by `a`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R m : Type*} [CommSemiring R] (n : Type*) [Fintype n] [DecidableEq n]

/-- The subgroup fixing the scalar matrix `a • 1`. -/
def congruenceSubgroup (a : R) : Subgroup (GL n R) :=
  MulAction.stabilizer (GL n R) (a • (1 : Matrix n n R))

/-- An invertible matrix fixes `a • 1` exactly when scaling it by `a` yields `a • 1`. -/
@[simp]
theorem mem_congruenceSubgroup_iff (a : R) (Y : GL n R) :
    Y ∈ congruenceSubgroup n a ↔ a • (Y : Matrix n n R) = a • 1 := by
  simp [congruenceSubgroup, MulAction.mem_stabilizer_iff, Units.smul_def]

/-- Right multiplication by a congruence-subgroup element preserves a scaled equation. -/
theorem mul_congruenceSubgroup_eq_smul_iff {n : Type*} [Fintype n] [DecidableEq n] (a : R)
    (A B : Matrix m n R) (Y : congruenceSubgroup n a) :
    A * ((Y : GL n R) : Matrix n n R) = a • B ↔ A = a • B := by
  have hY := (mem_congruenceSubgroup_iff n a Y).1 Y.property
  have h_fix : a • B * ((Y : GL n R) : Matrix n n R) = a • B := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, hY, Matrix.mul_smul, Matrix.mul_one]
  constructor
  · intro h
    have h_cancel (X : Matrix m n R) :
        X * ((Y : GL n R) : Matrix n n R) * ((Y : GL n R)⁻¹).val = X := by
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← h_fix] at h
    simpa only [h_cancel] using congrArg (fun X ↦ X * ((Y : GL n R)⁻¹).val) h
  · rintro rfl
    exact h_fix

end Matrix.GeneralLinearGroup
