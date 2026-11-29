/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Change of basis with equal Gram matrices

If two invertible frames pull back a form to the same Gram matrix, the change of frame taking
one to the other belongs to the unitary group of the original form.
-/

public section

namespace Matrix

/-- If `Y` and `Z` pull back the same matrix `J` to equal Gram matrices, the change of basis
`Y * Z⁻¹` preserves `J`. No nondegeneracy of `J` is required. -/
theorem mul_inv_mem_unitaryGroupOf_of_star_mul_mul_eq {R ι : Type*} [Semiring R] [StarRing R]
    [Fintype ι] [DecidableEq ι] {J : Matrix ι ι R} {Y Z : GL ι R}
    (h : star (Y : Matrix ι ι R) * J * Y = star (Z : Matrix ι ι R) * J * Z) :
    Y * Z⁻¹ ∈ unitaryGroupOf J := by
  have hY := conjTranspose_mul_mul_mul_of_star_mul_mul_eq h
    (↑Z⁻¹ : Matrix ι ι R) (↑Z⁻¹ : Matrix ι ι R)
  have hZ := conjTranspose_mul_mul_mul_of_star_mul_mul_eq
    (rfl : star (Z : Matrix ι ι R) * J * Z = _) (↑Z⁻¹ : Matrix ι ι R) (↑Z⁻¹ : Matrix ι ι R)
  rw [mem_unitaryGroupOf_iff, Units.val_mul, star_eq_conjTranspose]
  simpa only [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    using hY.trans hZ.symm

end Matrix
