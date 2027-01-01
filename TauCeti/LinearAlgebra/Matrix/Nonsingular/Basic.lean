/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Nonsingular matrix products and evaluation matrices

If `M * J = c • 1` for a left-regular scalar `c`, then `M` is injective on vectors, even though it
need not be invertible: `c • 1` is right-regular, hence so is `M`, and for square matrices over a
commutative semiring with cancellative addition right and left regularity agree. If a matrix
product is nonsingular, the columns of the right factor are linearly independent; this applies
in particular to a nonsingular Gram matrix.

Evaluating a finite family `u` of vectors against as many linear functionals `f` gives a square
matrix `f i (u j)`. If it is nonsingular, or over a ring without zero divisors has nonzero
determinant, then `u` is linearly independent: a relation among the `u j` is a relation among the
columns of the matrix. This says nothing about whether `u` spans; that needs a separate bound on
the dimension of the ambient space.

## Main results

* `Matrix.mulVec_injective_of_mul_eq_smul_one`: `M * J = c • 1` with `c` left-regular forces
  `M.mulVec` to be injective.
* `Matrix.Nonsingular.linearIndependent_col_of_mul`: the right factor of a nonsingular matrix
  product has linearly independent columns.
* `LinearIndependent.of_nonsingular`, `LinearIndependent.of_det_ne_zero`: a family of vectors
  whose square matrix of values under a family of linear functionals is nonsingular, or has
  nonzero determinant, is linearly independent.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [IsCancelAdd R]

/-- If `M * J = c • 1` for a left-regular scalar `c`, then multiplication of vectors by `M` is
injective. -/
theorem mulVec_injective_of_mul_eq_smul_one {c : R} (hc : IsLeftRegular c) {M J : Matrix n n R}
    (h : M * J = c • (1 : Matrix n n R)) : Function.Injective M.mulVec := by
  rw [← isLeftRegular_iff_mulVec_injective, isLeftRegular_iff_isRightRegular]
  refine IsRightRegular.of_mul (a := J) fun X Y hXY ↦ ext fun i j ↦ hc ?_
  simpa [h, mul_comm c] using congr_fun₂ hXY i j

/-- If a product of two rectangular matrices is nonsingular, the right factor has linearly
independent columns. In particular, this applies to `Cᴴ * J * C` with right factor `C`. -/
theorem Nonsingular.linearIndependent_col_of_mul {m : Type*} [Fintype m]
    {A : Matrix n m R} {B : Matrix m n R} (h : (A * B).Nonsingular) :
    LinearIndependent R B.col := by
  rw [← mulVec_injective_iff]
  have hinj := mulVec_injective_iff.mpr h.linearIndependent_col
  exact fun x y hxy ↦ hinj (by simp only [← mulVec_mulVec, hxy])

end Matrix

namespace LinearIndependent

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]

/-- A finite family `u` of vectors is linearly independent if, for some family `f` of linear
functionals with the same index type, the square matrix of values `f i (u j)` is nonsingular. The
functionals may be, for instance, selected coordinates `x ↦ S x (e i)` of a linear map
`S : M →ₗ[R] κ → R`. -/
theorem of_nonsingular [CommSemiring R] [IsCancelAdd R] [Module R M] (f : ι → Module.Dual R M)
    {u : ι → M} (h : (Matrix.of fun i j ↦ f i (u j)).Nonsingular) : LinearIndependent R u :=
  -- The map `x ↦ (f i x)ᵢ` sends `u j` to column `j` of the matrix, by definition.
  .of_comp (LinearMap.pi f) h.linearIndependent_col

/-- A finite family `u` of vectors is linearly independent if, for some family `f` of linear
functionals with the same index type, the square matrix of values `f i (u j)` has nonzero
determinant. -/
theorem of_det_ne_zero [CommRing R] [NoZeroDivisors R] [Module R M] (f : ι → Module.Dual R M)
    {u : ι → M} (h : (Matrix.of fun i j ↦ f i (u j)).det ≠ 0) : LinearIndependent R u :=
  of_nonsingular f <| Matrix.nonsingular_iff_det_mem_nonZeroDivisors.2 <|
    mem_nonZeroDivisors_of_ne_zero h

end LinearIndependent
