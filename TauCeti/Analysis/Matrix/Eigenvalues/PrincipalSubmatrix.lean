/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Spectrum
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

/-- The derivative of the characteristic polynomial of a Hermitian matrix at the eigenvalue `λᵢ` is
`∏_{k ≠ i} (λᵢ - λₖ)`. -/
private theorem eval_derivative_charpoly_eigenvalues (hA : A.IsHermitian) (i : ι) :
    (derivative A.charpoly).eval (hA.eigenvalues i : 𝕜) =
      ∏ k ∈ Finset.univ.erase i, ((hA.eigenvalues i - hA.eigenvalues k : ℝ) : 𝕜) := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun k ↦ (hA.eigenvalues k : 𝕜)) (Finset.mem_univ i)
  rw [Lagrange.nodal_eq, ← hA.charpoly_eq, Lagrange.eval_nodal] at h
  simpa only [RCLike.ofReal_sub] using h

/-- The adjugate of `λᵢ - A` acts on the eigenbasis of a Hermitian matrix `A` through the
eigenvector `uᵢ` only: it multiplies `uᵢ` by the derivative of the characteristic polynomial at `λᵢ`
and maps the other eigenvectors to zero, also those with the eigenvalue `λᵢ`. -/
private theorem adjugate_scalar_sub_mulVec_eigenvectorBasis (hA : A.IsHermitian) (i k : ι) :
    (scalar ι (hA.eigenvalues i : 𝕜) - A).adjugate *ᵥ hA.eigenvectorBasis k =
      if k = i then (derivative A.charpoly).eval (hA.eigenvalues i : 𝕜) • ⇑(hA.eigenvectorBasis k)
      else 0 := by
  set μ : 𝕜 := (hA.eigenvalues i : 𝕜)
  have hcol : A *ᵥ hA.eigenvectorBasis k = (hA.eigenvalues k : 𝕜) • ⇑(hA.eigenvectorBasis k) := by
    simpa using hA.mulVec_eigenvectorBasis k
  split_ifs with hk
  · rw [eval_derivative_charpoly_eigenvalues]
    exact hA.adjugate_scalar_sub_mulVec_eq_prod_smul (by rw [hcol, hk])
  by_cases hki : hA.eigenvalues k = hA.eigenvalues i
  · rw [hA.adjugate_scalar_sub_mulVec_eq_prod_smul (k₀ := i) (by rw [hcol, hki]),
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by simp [hki]), zero_smul]
  · have hdet : (scalar ι μ - A).det = 0 :=
      hA.det_scalar_eigenvalues₀_sub_eq_zero ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    have h := congrArg ((scalar ι μ - A).adjugate *ᵥ ·) (show (scalar ι μ - A) *ᵥ
      hA.eigenvectorBasis k = (μ - (hA.eigenvalues k : 𝕜)) • ⇑(hA.eigenvectorBasis k) by
        rw [sub_mulVec, hcol, sub_smul, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
          one_mulVec])
    simp only [mulVec_mulVec, adjugate_mul, hdet, zero_smul, zero_mulVec, mulVec_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left
      (sub_ne_zero.2 fun h' ↦ hki (RCLike.ofReal_injective h'.symm))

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
  have hcol (k : ι) : U.col k = hA.eigenvectorBasis k :=
    funext fun y ↦ (Matrix.col_apply U k y).trans (hA.eigenvectorUnitary_apply y k)
  -- Expand the diagonal entry of the adjugate in the eigenbasis.
  have hEU : E x x = ∑ k, (E *ᵥ U.col k) x * star (U x k) := by
    conv_lhs => rw [← Matrix.mul_one E, ← hU, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply, Matrix.star_apply]
  rw [eval_charpoly_submatrix_ne, ← hE, hEU]
  simp only [hcol, hE, adjugate_scalar_sub_mulVec_eigenvectorBasis]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp), ite_eq_left rfl,
    Pi.smul_apply, smul_eq_mul, show U x i = hA.eigenvectorBasis i x from
      hA.eigenvectorUnitary_apply x i, mul_assoc, RCLike.star_def, RCLike.mul_conj, mul_comm,
    RCLike.ofReal_pow]

end Matrix.IsHermitian
