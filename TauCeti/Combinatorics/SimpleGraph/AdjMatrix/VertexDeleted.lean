/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.MainEigenvalue
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The characteristic polynomial of a vertex-deleted graph

Let `A` be the real adjacency matrix of a finite simple graph `G`, and for a real `θ` let `P_θ` be
the matrix of the orthogonal projection onto the `θ`-eigenspace of `A`
(`SimpleGraph.adjEigenspaceProjection`). For a real `t` that is not an eigenvalue, the resolvent is
`(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`, the sum over the distinct eigenvalues. Its diagonal entry at a
vertex `x` is the quotient of the characteristic polynomials of `G - x` and `G` at `t`, where the
adjacency matrix of `G - x` is the principal submatrix of `A` on the other vertices.

## Main results

* `SimpleGraph.smul_one_sub_adjMatrix_mul_sum`: `(t I - A) ∑_θ (t - θ)⁻¹ P_θ = I`.
* `SimpleGraph.inv_smul_one_sub_adjMatrix`: `(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`.
* `SimpleGraph.eval_charpoly_submatrix_compl`: `p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), §4.2, (4.2.7)–(4.2.8), pp. 82–83.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a real `t` that is not an adjacency eigenvalue, `∑_θ (t - θ)⁻¹ P_θ`, the sum over the
distinct eigenvalues, is a right inverse of `t I - A`. -/
theorem smul_one_sub_adjMatrix_mul_sum {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    (t • 1 - G.adjMatrix ℝ) *
      ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ = 1 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun θ hθ ↦ ?_).trans G.sum_adjEigenspaceProjection
  have h : t - θ ≠ 0 := sub_ne_zero.2 fun h ↦ ht (h ▸ Multiset.mem_toFinset.1 hθ)
  rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    adjMatrix_mul_adjEigenspaceProjection, ← sub_smul, inv_smul_smul₀ h]

/-- **The resolvent of the adjacency matrix.** For a real `t` that is not an eigenvalue,
`(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`, the sum over the distinct eigenvalues. -/
theorem inv_smul_one_sub_adjMatrix {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    (t • 1 - G.adjMatrix ℝ)⁻¹ =
      ∑ θ ∈ G.adjSpectrum.toFinset, (t - θ)⁻¹ • G.adjEigenspaceProjection θ :=
  inv_eq_right_inv (G.smul_one_sub_adjMatrix_mul_sum ht)

/-- **The characteristic polynomial of a vertex-deleted graph.** For a vertex `x` and a real `t`
that is not an adjacency eigenvalue of `G`, the characteristic polynomial of the principal submatrix
of `A` on the vertices other than `x`, the adjacency matrix of `G - x`, satisfies
`p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`, the sum over the distinct eigenvalues of `G`. -/
theorem eval_charpoly_submatrix_compl (x : V) {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    ((G.adjMatrix ℝ).submatrix (Subtype.val : {y // y ≠ x} → V) Subtype.val).charpoly.eval t =
      (G.adjMatrix ℝ).charpoly.eval t *
        ∑ θ ∈ G.adjSpectrum.toFinset, G.adjEigenspaceProjection θ x x / (t - θ) := by
  have hsub : scalar {y // y ≠ x} t - (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val =
      (t • 1 - G.adjMatrix ℝ).submatrix Subtype.val Subtype.val := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply, Subtype.val_inj]
  rw [eval_charpoly, hsub, ← adjugate_apply_self_eq_det_submatrix,
    adjugate_eq_det_smul_of_mul_eq_one (G.smul_one_sub_adjMatrix_mul_sum ht), eval_charpoly,
    scalar_apply, ← smul_one_eq_diagonal]
  simp [Matrix.sum_apply, div_eq_inv_mul]

end SimpleGraph
