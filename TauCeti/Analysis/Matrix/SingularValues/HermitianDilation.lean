/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock

/-!
# The spectrum of the Hermitian dilation of a matrix

For a matrix `A`, the Hermitian dilation is the block matrix `[[0, Aᴴ], [A, 0]]`. Its eigenvalues
are the singular values of `A` and their negatives, and a singular value decomposition of `A`
gives an orthonormal eigenbasis of the dilation. This is how singular value problems are turned
into Hermitian eigenvalue problems.

For an `m × n` matrix `A` with singular values `σᵢ`, the characteristic polynomial of the
dilation satisfies `Xⁿ χ(X) = Xᵐ ∏ (X - σᵢ)(X + σᵢ)`, the product over `i < n`. For a square
matrix the powers of `X` cancel, and the decreasing eigenvalues of the dilation of order `2n` are
`σ₀, …, σ_{n-1}, -σ_{n-1}, …, -σ₀`.

If `A V = U Σ` and `Aᴴ U = V Σ`, as for a singular value decomposition `Uᴴ A V = Σ` with a real
diagonal `Σ`, then `[[0, Aᴴ], [A, 0]] W = W diag(Σ, -Σ)` for `W = [[V, V], [U, -U]]`. When `U`
and `V` have orthonormal columns, so has `W / √2`.

The operator form of these eigenvector relations, for `LinearMap.hermitianDilation`, is in
`TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum`, and the empirical spectral
measure of the dilation is `Matrix.spectralMeasure_fromBlocks_zero_conjTranspose`.

## Main statements

* `LinearMap.toMatrix_hermitianDilation`: the block matrix in a product of orthonormal bases.
* `Matrix.charpoly_fromBlocks_zero_conjTranspose_rect`: the rectangular formula with the
  factor `X ^ |m - n|` and the product over the first `min m n` singular values.
* `Matrix.X_pow_mul_charpoly_fromBlocks_zero_conjTranspose`: the characteristic polynomial of the
  dilation of a rectangular matrix.
* `Matrix.charpoly_fromBlocks_zero_conjTranspose`: the characteristic polynomial of the dilation
  of a square matrix is `∏ (X - σᵢ)(X + σᵢ)`.
* `Matrix.eigenvalues₀_fromBlocks_zero_conjTranspose`: the decreasing eigenvalues of the dilation
  of a square matrix.
* `Matrix.fromBlocks_zero_mul_fromBlocks_neg`: the block eigenvector
  equation.
* `Matrix.fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg_of_unitary`: the block
  eigenvector equation from a unitary singular value decomposition `Uᴴ A V = Σ`.
* `Matrix.inv_sqrt_two_smul_fromBlocks_self_self_neg_mem_unitary`: the eigenvector matrix, scaled
  by `1 / √2`, is unitary.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM (1997), Lecture 31,
  equations (31.2)–(31.3).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press
  (2013), Theorem 7.3.3.
-/

public section

noncomputable section

open Polynomial

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-! ### The characteristic polynomial -/

section Charpoly

variable [DecidableEq m] [DecidableEq n]

/-- **The characteristic polynomial of the Hermitian dilation**, rectangular form: for an `m × n`
matrix `A` with singular values `σᵢ`, the characteristic polynomial `χ` of `[[0, Aᴴ], [A, 0]]`
satisfies `Xⁿ χ = Xᵐ ∏ (X - σᵢ)(X + σᵢ)`, the product over `i < n`. -/
theorem X_pow_mul_charpoly_fromBlocks_zero_conjTranspose (A : Matrix m n 𝕜) :
    X ^ Fintype.card n * (fromBlocks 0 Aᴴ A 0).charpoly =
      X ^ Fintype.card m * ∏ i : Fin (Fintype.card n),
        (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
          (X + C (A.toEuclideanLin.singularValues i : 𝕜)) := by
  rw [X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂, charpoly_conjTranspose_mul_self, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, expand_X, expand_C, C_pow]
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
    ((X_pow_mul_charpoly_fromBlocks_zero_conjTranspose A).trans ?_)
  rw [← Finset.prod_range f]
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

/-- **The characteristic polynomial of the Hermitian dilation** of a square matrix `A` with
singular values `σᵢ` is `∏ (X - σᵢ)(X + σᵢ)`: the eigenvalues of `[[0, Aᴴ], [A, 0]]` are the
`±σᵢ`, with multiplicity. -/
theorem charpoly_fromBlocks_zero_conjTranspose (A : Matrix n n 𝕜) :
    (fromBlocks 0 Aᴴ A 0).charpoly =
      ∏ i : Fin (Fintype.card n), (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
        (X + C (A.toEuclideanLin.singularValues i : 𝕜)) :=
  mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (X_pow_mul_charpoly_fromBlocks_zero_conjTranspose A)

/-- **The eigenvalues of the Hermitian dilation.** For a square matrix `A` of order `N` with
singular values `σᵢ`, the decreasing eigenvalues of `[[0, Aᴴ], [A, 0]]` are
`σ₀, …, σ_{N-1}, -σ_{N-1}, …, -σ₀`: the `k`th one is `σₖ` for `k < N` and `-σ_{2N-1-k}` for
`N ≤ k`. -/
theorem eigenvalues₀_fromBlocks_zero_conjTranspose (A : Matrix n n 𝕜)
    (k : Fin (Fintype.card (n ⊕ n))) :
    (isHermitian_fromBlocks_zero_conjTranspose A).eigenvalues₀ k =
      if (k : ℕ) < Fintype.card n then A.toEuclideanLin.singularValues k
      else -A.toEuclideanLin.singularValues (2 * Fintype.card n - 1 - k) := by
  set σ := A.toEuclideanLin.singularValues
  set N := Fintype.card n
  set μ : Fin (Fintype.card (n ⊕ n)) → ℝ := fun k ↦
    if (k : ℕ) < N then σ k else -σ (2 * N - 1 - k)
  have hμ : Antitone μ := by
    intro a b hab
    have hab' : (a : ℕ) ≤ b := hab
    simp only [μ]
    split_ifs with hb ha ha
    · exact LinearMap.singularValues_antitone _ hab'
    · omega
    · linarith [LinearMap.singularValues_nonneg A.toEuclideanLin a,
        LinearMap.singularValues_nonneg A.toEuclideanLin (2 * N - 1 - b)]
    · exact neg_le_neg (LinearMap.singularValues_antitone _ (by omega))
  refine congrFun ((isHermitian_fromBlocks_zero_conjTranspose A).eigenvalues₀_eq_of_charpoly_eq
    hμ ?_) k
  have hcard : N + N = Fintype.card (n ⊕ n) := (Fintype.card_sum ..).symm
  rw [charpoly_fromBlocks_zero_conjTranspose, Finset.prod_mul_distrib,
    ← (finCongr hcard).prod_comp, Fin.prod_univ_add,
    ← Equiv.prod_comp Fin.revPerm fun i : Fin N ↦ X + C (σ i : 𝕜)]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [μ, σ]
  · have h : 2 * N - 1 - (i + N) = N - (i + 1) := by omega
    simp [μ, σ, h, Fin.val_rev, sub_eq_add_neg]

end Charpoly

/-! ### Eigenvectors -/

section Eigenvectors

variable {α l : Type*}

/-- If `A V = U S` and `B U = V S`, then
`[[0, B], [A, 0]] [[V, V], [U, -U]] = [[V, V], [U, -U]] diag (S, -S)`.
For `B = Aᴴ` and diagonal `S`, the nonzero columns of the second factor are eigenvectors of
the Hermitian dilation with eigenvalues given by the diagonal entries of `S` and `-S`. -/
theorem fromBlocks_zero_mul_fromBlocks_neg [Fintype l] [NonUnitalNonAssocRing α] {A : Matrix m n α}
    {B : Matrix n m α} {V : Matrix n l α} {U : Matrix m l α} {S : Matrix l l α}
    (hA : A * V = U * S) (hB : B * U = V * S) :
    fromBlocks 0 B A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  simp [fromBlocks_multiply, hA, hB]

/-- If `U` and `V` have orthonormal columns, then so has `[[V, V], [U, -U]]` up to the factor
`√2`: its Gram matrix is `2`. -/
theorem conjTranspose_fromBlocks_self_self_neg_mul_self [DecidableEq l]
    [NonAssocRing α] [StarRing α]
    {U : Matrix m l α} {V : Matrix n l α} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (fromBlocks V V U (-U))ᴴ * fromBlocks V V U (-U) = 2 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [hU, hV, conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel]
  rw [← one_add_one_eq_two, ← fromBlocks_one, fromBlocks_add, add_zero]

/-- If `U` and `V` are unitary, then so is `[[V, V], [U, -U]] / √2`. -/
theorem inv_sqrt_two_smul_fromBlocks_self_self_neg_mem_unitary [DecidableEq n]
    {U V : Matrix n n 𝕜} (hU : U ∈ unitary (Matrix n n 𝕜)) (hV : V ∈ unitary (Matrix n n 𝕜)) :
    (√2)⁻¹ • fromBlocks V V U (-U) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
  refine mem_unitaryGroup_iff'.mpr ?_
  rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
    conjTranspose_fromBlocks_self_self_neg_mul_self (Unitary.star_mul_self_of_mem hU)
      (Unitary.star_mul_self_of_mem hV)]
  simp [← mul_inv, inv_smul_eq_iff₀, two_smul, one_add_one_eq_two]

/-- **Eigenvectors of the Hermitian dilation from a singular value decomposition.** If
`Uᴴ A V = Σ` with `U`, `V` unitary and `Σ` Hermitian, such as the real diagonal of the singular
values of `A`, then `[[0, Aᴴ], [A, 0]] W = W diag(Σ, -Σ)` for `W = [[V, V], [U, -U]]`. -/
theorem fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg_of_unitary [DecidableEq n]
    [Ring α] [StarRing α] {A U V S : Matrix n n α} (hU : U ∈ unitary (Matrix n n α))
    (hV : V ∈ unitary (Matrix n n α)) (hS : Uᴴ * A * V = S) (hSh : S.IsHermitian) :
    fromBlocks 0 Aᴴ A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  have hU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hV' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  refine fromBlocks_zero_mul_fromBlocks_neg ?_ ?_
  · rw [← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · rw [← hSh.eq, ← hS, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]

end Eigenvectors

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
