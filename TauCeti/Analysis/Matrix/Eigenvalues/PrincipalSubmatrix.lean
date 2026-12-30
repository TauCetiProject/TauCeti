/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Lagrange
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
  set μ : 𝕜 := (hA.eigenvalues i : 𝕜)
  set E := (scalar ι μ - A).adjugate
  set U : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hcol (k : ι) : A *ᵥ (U.col k) = (hA.eigenvalues k : 𝕜) • U.col k := by
    simpa [U, Matrix.col] using hA.mulVec_eigenvectorBasis k
  have hD : (derivative A.charpoly).eval μ =
      ∏ k ∈ Finset.univ.erase i, ((hA.eigenvalues i - hA.eigenvalues k : ℝ) : 𝕜) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq
      (v := fun k ↦ (hA.eigenvalues k : 𝕜)) (Finset.mem_univ i)
    rw [Lagrange.nodal_eq, ← hA.charpoly_eq, Lagrange.eval_nodal] at h
    simpa only [RCLike.ofReal_sub] using h
  -- The adjugate of `λᵢ - A` acts on the eigenbasis through the eigenvector `uᵢ` only.
  have hE (k : ι) : E *ᵥ U.col k =
      if k = i then (derivative A.charpoly).eval μ • U.col k else 0 := by
    split_ifs with hk
    · rw [hD]
      exact hA.adjugate_scalar_sub_mulVec_eq_prod_smul (by rw [hcol, hk])
    by_cases hki : hA.eigenvalues k = hA.eigenvalues i
    · rw [hA.adjugate_scalar_sub_mulVec_eq_prod_smul (k₀ := i) (by rw [hcol, hki]),
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by simp [hki]), zero_smul]
    · have hdet : (scalar ι μ - A).det = 0 := by
        rw [← eval_charpoly, hA.charpoly_eq, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])
      have h := congrArg (E *ᵥ ·) (show (scalar ι μ - A) *ᵥ U.col k =
        (μ - (hA.eigenvalues k : 𝕜)) • U.col k by
          rw [sub_mulVec, hcol, sub_smul, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
            one_mulVec])
      simp only [mulVec_mulVec, E, adjugate_mul, hdet, zero_smul, zero_mulVec, mulVec_smul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left
        (sub_ne_zero.2 fun h' ↦ hki (RCLike.ofReal_injective h'.symm))
  have hEU : E x x = ∑ k, (E *ᵥ U.col k) x * star (U x k) := by
    conv_lhs => rw [← Matrix.mul_one E, ← hU, ← Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hUx : U x i = hA.eigenvectorBasis i x := hA.eigenvectorUnitary_apply x i
  refine Eq.trans ?_ (hEU.symm.trans (eval_charpoly_submatrix_ne A x μ).symm)
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hE, hk]) (by simp), hE, ite_eq_left rfl,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_assoc, RCLike.star_def, RCLike.mul_conj,
    mul_comm, RCLike.ofReal_pow, hUx]

end Matrix.IsHermitian
