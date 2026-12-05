/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Scalar action on a Hermitian projection

A unitary scalar on the image of a Hermitian projection, acting as the identity on its
kernel, gives a unitary matrix. This construction also works over rings of finite adeles.
-/

public section

namespace Matrix.IsHermitian

/-- Multiplication by a unitary scalar on the image of a Hermitian idempotent, and by one on
its kernel, is unitary. -/
theorem one_add_sub_one_smul_mem_unitary {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {P : Matrix n n R} (hP : P.IsHermitian)
    (hP₂ : IsIdempotentElem P) (u : unitary R) :
    1 + ((u : R) - 1) • P ∈ unitary (Matrix n n R) := by
  have hmul (a b : R) : (1 + a • P) * (1 + b • P) = 1 + (a + b + a * b) • P := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, hP₂.eq, add_smul, mul_comm b a]
    abel
  have hc (a b : R) (h : a * b = 1) : (a - 1) + (b - 1) + (a - 1) * (b - 1) = 0 := by
    linear_combination h
  rw [mem_unitary_iff_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    hP.eq, star_sub, star_one, hmul, hmul, hc _ _ (Unitary.coe_star_mul_self u),
    hc (u : R) (star (u : R)) (Unitary.coe_mul_star_self u), zero_smul, add_zero]
  exact ⟨rfl, rfl⟩

end Matrix.IsHermitian
