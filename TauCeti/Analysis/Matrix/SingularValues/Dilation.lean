/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock

/-!
# The Hermitian dilation of a matrix

The Hermitian dilation of an `m × n` matrix `A` over `ℝ` or `ℂ` is the block matrix
`H = [[0, Aᴴ], [A, 0]]` of order `n + m`. It is the matrix of the operator dilation
`LinearMap.hermitianDilation` in a product of orthonormal bases. This file describes its spectrum.

The characteristic polynomial of `H` is `X ^ |m - n| ∏ (X - σᵢ) (X + σᵢ)`, the product being over
the first `min m n` singular values `σᵢ` of `A`. So the eigenvalues of `H`, with multiplicities,
are the numbers `σᵢ` and `-σᵢ`, and `|m - n|` further zeros; a zero singular value contributes a
double eigenvalue `0`.

If `A V = U S` and `Aᴴ U = V S`, as for the factors of a singular value decomposition, then
`H [[V, V], [U, -U]] = [[V, V], [U, -U]] diag (S, -S)`. If `U` and `V` are unitary, then so is
`[[V, V], [U, -U]] / √2`, and its columns are orthonormal eigenvectors of `H` when `S` is diagonal.

## Main results

* `Matrix.charpoly_fromBlocks_zero_conjTranspose_rect`: the characteristic polynomial of the
  dilation of a rectangular matrix.
* `Matrix.charpoly_fromBlocks_zero_conjTranspose`: the case of a square matrix.
* `Matrix.fromBlocks_zero_mul_fromBlocks_neg`: the block form of the eigenvector equation.
* `Matrix.fromBlocks_zero_conjTranspose_mul_of_isHermitian`: the eigenvector equation
  for unitary `U`, `V` with `Uᴴ A V` Hermitian, in particular for a singular value decomposition.
* `Matrix.inv_sqrt_two_smul_fromBlocks_neg_mem_unitary`: `[[V, V], [U, -U]] / √2` is unitary.
* `LinearMap.toMatrix_hermitianDilation`: the matrix of the operator dilation.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, (31.2)–(31.3), p. 235.
-/

public section

open Polynomial

namespace Matrix

section Charpoly

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- The characteristic polynomial of `Aᴴ A` at `X ^ 2` is the product of the `(X - σᵢ) (X + σᵢ)`
over the first `card n` singular values `σᵢ` of `A`. -/
private theorem expand_charpoly_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    expand 𝕜 2 (Aᴴ * A).charpoly =
      ∏ i ∈ Finset.range (Fintype.card n), (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
        (X + C (A.toEuclideanLin.singularValues i : 𝕜)) := by
  rw [(isHermitian_conjTranspose_mul_self A).charpoly_eq_prod_eigenvalues₀, map_prod,
    Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues, map_sub, expand_X, expand_C,
    RCLike.ofReal_pow, C_pow]
  ring

/-- **The spectrum of the Hermitian dilation.** For an `m × n` matrix `A` with singular values
`σᵢ`, the characteristic polynomial of `[[0, Aᴴ], [A, 0]]` is `X ^ |m - n|` times the product of
the `(X - σᵢ) (X + σᵢ)` over `i < min m n`. The exponent `|m - n|` is written with truncated
subtraction. -/
theorem charpoly_fromBlocks_zero_conjTranspose_rect (A : Matrix m n 𝕜) :
    (fromBlocks 0 Aᴴ A 0).charpoly =
      X ^ ((Fintype.card m - Fintype.card n) + (Fintype.card n - Fintype.card m)) *
        ∏ i ∈ Finset.range (min (Fintype.card m) (Fintype.card n)),
          (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
            (X + C (A.toEuclideanLin.singularValues i : 𝕜)) := by
  set μ := Fintype.card m
  set ν := Fintype.card n
  set f : ℕ → 𝕜[X] := fun i ↦ (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
    (X + C (A.toEuclideanLin.singularValues i : 𝕜))
  refine mul_left_cancel₀ (pow_ne_zero ν X_ne_zero)
    ((X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂ Aᴴ A).trans ?_)
  rw [expand_charpoly_conjTranspose_mul_self]
  -- the singular values from `min m n` on vanish, and contribute factors `X ^ 2`
  have htail : ∏ i ∈ Finset.range ν, f i =
      (∏ i ∈ Finset.range (min μ ν), f i) * X ^ (2 * (ν - min μ ν)) := by
    rw [← Finset.prod_range_mul_prod_Ico f (min_le_right μ ν), pow_mul, ← Nat.card_Ico,
      ← Finset.prod_const]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [f, singularValues_toEuclideanLin_eq_zero_of_min_le A (Finset.mem_Ico.1 hi).1,
      RCLike.ofReal_zero, C_0, sub_zero, add_zero, sq]
  rw [htail, mul_left_comm, ← pow_add, ← mul_assoc, ← pow_add, mul_comm]
  congr 2
  omega

/-- **The spectrum of the Hermitian dilation of a square matrix.** The characteristic polynomial
of `[[0, Aᴴ], [A, 0]]` is `∏ (X - σᵢ) (X + σᵢ)`, so the eigenvalues of this matrix, with
multiplicities, are the `σᵢ` and the `-σᵢ`. -/
theorem charpoly_fromBlocks_zero_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (fromBlocks 0 Aᴴ A 0).charpoly =
      ∏ i : Fin n, (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
        (X + C (A.toEuclideanLin.singularValues i : 𝕜)) := by
  rw [charpoly_fromBlocks_zero_conjTranspose_rect]
  simp only [Fintype.card_fin, tsub_self, add_zero, pow_zero, one_mul, min_self]
  exact Finset.prod_range _

end Charpoly

section Eigenvectors

variable {R m n k : Type*} [Fintype m] [Fintype n]

/-- If `A V = U S` and `B U = V S`, then
`[[0, B], [A, 0]] [[V, V], [U, -U]] = [[V, V], [U, -U]] diag (S, -S)`. -/
theorem fromBlocks_zero_mul_fromBlocks_neg [Fintype k] [NonUnitalNonAssocRing R] {A : Matrix m n R}
    {B : Matrix n m R} {V : Matrix n k R} {U : Matrix m k R} {S : Matrix k k R}
    (hA : A * V = U * S) (hB : B * U = V * S) :
    fromBlocks 0 B A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  simp [fromBlocks_multiply, hA, hB]

/-- If `U` and `V` have orthonormal columns, `[[V, V], [U, -U]]` has Gram matrix `2`. -/
theorem conjTranspose_fromBlocks_neg_mul_self [DecidableEq k] [NonAssocRing R] [StarRing R]
    {V : Matrix n k R} {U : Matrix m k R} (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1) :
    (fromBlocks V V U (-U))ᴴ * fromBlocks V V U (-U) = 2 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← one_add_one_eq_two, ← fromBlocks_one,
    fromBlocks_add]
  simp [hV, hU]

end Eigenvectors

section Unitary

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {U V : Matrix n n 𝕜}

/-- For unitary `U` and `V`, the matrix `[[V, V], [U, -U]] / √2` is unitary. -/
theorem inv_sqrt_two_smul_fromBlocks_neg_mem_unitary (hU : U ∈ unitary (Matrix n n 𝕜))
    (hV : V ∈ unitary (Matrix n n 𝕜)) :
    (√2 : ℝ)⁻¹ • fromBlocks V V U (-U) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
  have hgram : (fromBlocks V V U (-U))ᴴ * fromBlocks V V U (-U) = 2 :=
    conjTranspose_fromBlocks_neg_mul_self (Unitary.star_mul_self_of_mem hV)
      (Unitary.star_mul_self_of_mem hU)
  have htwo : (2 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = (2 : ℝ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  refine mem_unitaryGroup_iff'.2 ?_
  rw [star_eq_conjTranspose, conjTranspose_smul, star_trivial, smul_mul_smul_comm, hgram,
    ← mul_inv, Real.mul_self_sqrt zero_le_two, htwo, inv_smul_smul₀ two_ne_zero]

/-- **Eigenvectors of the Hermitian dilation.** Let `U`, `V` be unitary and let `S = Uᴴ A V` be
Hermitian. Then `[[0, Aᴴ], [A, 0]] [[V, V], [U, -U]] = [[V, V], [U, -U]] diag (S, -S)`. If
`S = diag (σᵢ)` is the matrix of a singular value decomposition of `A`, this says that the columns
of `[[V, V], [U, -U]]` are eigenvectors of the dilation for the eigenvalues `σᵢ` and `-σᵢ`. -/
theorem fromBlocks_zero_conjTranspose_mul_of_isHermitian {A S : Matrix n n 𝕜}
    (hU : U ∈ unitary (Matrix n n 𝕜)) (hV : V ∈ unitary (Matrix n n 𝕜)) (hS : S.IsHermitian)
    (h : Uᴴ * A * V = S) :
    fromBlocks 0 Aᴴ A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have hV' : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  refine fromBlocks_zero_mul_fromBlocks_neg ?_ ?_
  · rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · rw [← hS.eq, ← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hV', Matrix.one_mul]

end Unitary

end Matrix

namespace LinearMap

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

open Matrix in
/-- In a product of orthonormal bases, the matrix of the Hermitian dilation of a linear map `A`
with matrix `M` is `[[0, Mᴴ], [M, 0]]`. -/
theorem toMatrix_hermitianDilation (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 F)
    (A : E →ₗ[𝕜] F) :
    LinearMap.toMatrix (b.prod c).toBasis (b.prod c).toBasis A.hermitianDilation =
      fromBlocks 0 (LinearMap.toMatrix b.toBasis c.toBasis A)ᴴ
        (LinearMap.toMatrix b.toBasis c.toBasis A) 0 := by
  rw [← LinearMap.toMatrix_adjoint]
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

end LinearMap
