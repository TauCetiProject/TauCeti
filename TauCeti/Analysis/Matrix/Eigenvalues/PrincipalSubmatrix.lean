/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Nodal
import TauCeti.LinearAlgebra.Matrix.Charpoly.PrincipalMinor

/-!
# Characteristic polynomial of a principal submatrix

Deleting one row and the corresponding column of a Hermitian matrix gives a principal
minor of `t I - A` that can be computed from the diagonal of the resolvent. For adjacency
matrices this gives the vertex-deleted characteristic polynomial formula. At the eigenvalues it
becomes the eigenvector–eigenvalue identity, which gives the squared moduli of the coordinates of
the eigenvectors from the characteristic polynomials of the matrix and of its principal submatrices.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), §4.2, (4.2.7)–(4.2.8), pp. 82–83.
* P. B. Denton, S. J. Parke, T. Tao, X. Zhang, *Eigenvectors from eigenvalues: a survey of a basic
  identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58, Theorem 1.
-/

public section

open Polynomial

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- Off the spectrum, the characteristic polynomial after deleting index `x` equals that
of `A` times the diagonal entry of the spectral expansion of the resolvent at `x`. -/
theorem eval_charpoly_submatrix_ne_eq_mul_sum_eigenspaceProjection (hA : A.IsHermitian)
    (x : ι) {t : 𝕜} (ht : t ∉ spectrum 𝕜 A) :
    (A.submatrix (Subtype.val : {y // y ≠ x} → ι) Subtype.val).charpoly.eval t =
      A.charpoly.eval t * ∑ μ ∈ Finset.univ.image hA.eigenvalues,
        hA.eigenspaceProjection μ x x / (t - μ) := by
  have h := hA.smul_one_sub_mul_sum_eigenspaceProjection ht
  rw [smul_one_eq_diagonal, ← scalar_apply] at h
  rw [eval_charpoly_submatrix_ne_of_mul_eq_one h x]
  simp [Matrix.sum_apply, div_eq_inv_mul]

/-- **The eigenvector–eigenvalue identity.** For the eigenvector `uᵢ` of a Hermitian matrix `A` in
Mathlib's eigenbasis, with eigenvalue `λᵢ`, the squared modulus of the coordinate `uᵢ(x)` times the
derivative of the characteristic polynomial of `A` at `λᵢ`, that is times `∏_{k ≠ i} (λᵢ - λₖ)`, is
the value at `λᵢ` of the characteristic polynomial of `A` with row and column `x` deleted. At a
repeated eigenvalue both sides vanish. -/
theorem norm_sq_eigenvectorBasis_mul_eval_derivative_charpoly (hA : A.IsHermitian) (i x : ι) :
    ((‖hA.eigenvectorBasis i x‖ ^ 2 : ℝ) : 𝕜) *
        (derivative A.charpoly).eval (hA.eigenvalues i : 𝕜) =
      (A.submatrix (Subtype.val : {y // y ≠ x} → ι) Subtype.val).charpoly.eval
        (hA.eigenvalues i : 𝕜) := by
  set E := (scalar ι (hA.eigenvalues i : 𝕜) - A).adjugate with hE
  set U : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hcol (k : ι) : U.col k = hA.eigenvectorBasis k := hA.eigenvectorUnitary_col_eq k
  -- Expand the diagonal entry of the adjugate in the eigenbasis.
  have hEU : E x x = ∑ k, (E *ᵥ U.col k) x * star (U x k) := by
    conv_lhs => rw [← Matrix.mul_one E, ← hU, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply, Matrix.star_apply]
  rw [eval_charpoly_submatrix_ne, ← hE, hEU]
  simp only [hcol, hE, adjugate_scalar_sub_mulVec_eigenvectorBasis]
  -- Only the summand of the eigenvector `i` survives.
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  have hUi : U x i = hA.eigenvectorBasis i x := hA.eigenvectorUnitary_apply x i
  simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, hUi, RCLike.star_def, mul_assoc,
    RCLike.mul_conj, RCLike.ofReal_pow]
  exact mul_comm _ _

end Matrix.IsHermitian
