/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.MainEigenvalue
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalSubmatrix

/-!
# The characteristic polynomial of a vertex-deleted graph

Let `A` be the real adjacency matrix of a finite simple graph `G`, and for a real `θ` let `P_θ` be
the matrix of the orthogonal projection onto the `θ`-eigenspace of `A`
(`SimpleGraph.adjEigenspaceProjection`). For a real `t` that is not an eigenvalue, the resolvent is
`(t I - A)⁻¹ = ∑_θ (t - θ)⁻¹ P_θ`, the sum over the distinct eigenvalues. Its diagonal entry at a
vertex `x` is the quotient of the characteristic polynomials of `G - x` and `G` at `t`, where the
adjacency matrix of `G - x` is the principal submatrix of `A` on the other vertices.

## Main results

* `SimpleGraph.eval_charpoly_submatrix_compl`: `p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), §4.2, (4.2.7)–(4.2.8), pp. 82–83.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The characteristic polynomial of a vertex-deleted graph.** For a vertex `x` and a real `t`
that is not an adjacency eigenvalue of `G`, the characteristic polynomial of the principal submatrix
of `A` on the vertices other than `x`, the adjacency matrix of `G - x`, satisfies
`p_{G - x}(t) = p_G(t) ∑_θ (P_θ)_{xx} / (t - θ)`, the sum over the distinct eigenvalues of `G`. -/
theorem eval_charpoly_submatrix_compl (x : V) {t : ℝ} (ht : t ∉ G.adjSpectrum) :
    ((G.adjMatrix ℝ).submatrix (Subtype.val : {y // y ≠ x} → V) Subtype.val).charpoly.eval t =
      (G.adjMatrix ℝ).charpoly.eval t *
        ∑ θ ∈ G.adjSpectrum.toFinset, G.adjEigenspaceProjection θ x x / (t - θ) := by
  simpa only [adjSpectrum_toFinset_eq_image_eigenvalues, adjEigenspaceProjection_def,
    RCLike.ofReal_real_eq_id, id_eq] using
    (G.isHermitian_adjMatrix ℝ).eval_charpoly_submatrix_compl x (mt G.mem_adjSpectrum_iff.mpr ht)

end SimpleGraph
