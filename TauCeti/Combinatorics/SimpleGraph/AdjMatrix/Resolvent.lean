/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.MainEigenvalue
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalSubmatrix

/-!
# The resolvent of the adjacency matrix and vertex-deleted graphs

Let `G` be a finite simple graph with real adjacency matrix `A`, and for a real `θ` let `P_θ` be
the orthogonal projection onto the `θ`-eigenspace of `A` (`SimpleGraph.adjEigenspaceProjection`).
For a real `t` that is not an adjacency eigenvalue, the spectral decomposition gives the resolvent

`(t I - A)⁻¹ = ∑_θ P_θ / (t - θ)`,

the sum over the distinct eigenvalues `θ`. By Cramer's rule, the diagonal entry of the resolvent at
a vertex `x` is `p_{G - x}(t) / p_G(t)`, where `p_G` is the characteristic polynomial of `A` and
`p_{G - x}` that of the principal submatrix of `A` obtained by deleting the row and the column of
`x`, the adjacency matrix of the vertex-deleted graph `G - x`. Together:

`p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`.

The numbers `(P_θ)_{xx}` are the squares of the angles at `x`; so the characteristic polynomial of
`G` and the angles at `x` determine that of `G - x`.

The three results below are the specializations to `A` of the corresponding results for
Hermitian matrices, `Matrix.IsHermitian.smul_one_sub_mul_sum_eigenspaceProjection`,
`Matrix.IsHermitian.inv_smul_one_sub_eq_sum_eigenspaceProjection` and
`Matrix.IsHermitian.eval_charpoly_submatrix_ne_eq_mul_sum_eigenspaceProjection`.

## Main results

* `SimpleGraph.scalar_sub_adjMatrix_mul_sum_adjEigenspaceProjection`: off the spectrum,
  `(t I - A) ∑_θ (t - θ)⁻¹ P_θ = I`.
* `SimpleGraph.inv_scalar_sub_adjMatrix_eq_sum_adjEigenspaceProjection`: off the spectrum,
  `(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`.
* `SimpleGraph.eval_charpoly_submatrix_compl`: off the spectrum,
  `p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), Section 4.2, (4.2.7) and (4.2.8),
  pp. 82–83.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a real `t` that is not an adjacency eigenvalue, `∑_θ (t - θ)⁻¹ P_θ`, the sum over the
distinct eigenvalues `θ`, is a right inverse of `t I - A`. -/
theorem scalar_sub_adjMatrix_mul_sum_adjEigenspaceProjection {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    (scalar V t - G.adjMatrix ℝ) *
        ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ = 1 := by
  have h := (G.isHermitian_adjMatrix ℝ).smul_one_sub_mul_sum_eigenspaceProjection
    (mt G.mem_adjSpectrum_iff.mpr ht)
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← adjEigenspaceProjection_def] at h
  rwa [scalar_apply, ← smul_one_eq_diagonal, adjSpectrum_toFinset_eq_image_eigenvalues]

/-- **The spectral decomposition of the resolvent.** For a real `t` that is not an adjacency
eigenvalue, `(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`, the sum over the distinct eigenvalues `θ`. -/
theorem inv_scalar_sub_adjMatrix_eq_sum_adjEigenspaceProjection {t : ℝ}
    (ht : t ∉ G.adjSpectrum) :
    (scalar V t - G.adjMatrix ℝ)⁻¹ =
      ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ :=
  inv_eq_right_inv (G.scalar_sub_adjMatrix_mul_sum_adjEigenspaceProjection ht)

/-- **The characteristic polynomial of a vertex-deleted graph.** For a vertex `x` and a real `t`
that is not an adjacency eigenvalue, `p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`, the sum over
the distinct eigenvalues `θ`, where `p_{G - x}` is the characteristic polynomial of the principal
submatrix of `A` obtained by deleting the row and the column of `x`. -/
theorem eval_charpoly_submatrix_compl (x : V) {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    ((G.adjMatrix ℝ).submatrix (Subtype.val : {y // y ≠ x} → V) Subtype.val).charpoly.eval t =
      (G.adjMatrix ℝ).charpoly.eval t *
        ∑ θ ∈ G.adjSpectrum.toFinset, G.adjEigenspaceProjection θ x x / (t - θ) := by
  have h := (G.isHermitian_adjMatrix ℝ).eval_charpoly_submatrix_ne_eq_mul_sum_eigenspaceProjection
    x (mt G.mem_adjSpectrum_iff.mpr ht)
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← adjEigenspaceProjection_def] at h
  rwa [adjSpectrum_toFinset_eq_image_eigenvalues]

end SimpleGraph
