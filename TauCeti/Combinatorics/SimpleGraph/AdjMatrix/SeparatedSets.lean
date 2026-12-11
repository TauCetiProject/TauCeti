/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Adjacency eigenvalues from separated induced subgraphs

Suppose a finite graph contains `m` nonempty, pairwise disjoint sets of vertices with no edges
between different sets. The `m`-th largest adjacency eigenvalue of the graph is at least the
smallest of the largest eigenvalues of the induced subgraphs on those sets.

`SimpleGraph.exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets` gives the
following formulation: for every index `i < m`, one of the induced subgraphs has largest
eigenvalue at most the ambient eigenvalue at index `i`. Thus either weak or strict common lower
bounds for the induced eigenvalues transfer to the ambient eigenvalue. In particular, this
allows estimates for separated balls to give lower bounds for higher adjacency eigenvalues.

Extending unit top eigenvectors of the induced subgraphs by zero gives orthonormal columns.
The compression of the adjacency matrix along these columns is diagonal, with their largest
eigenvalues on the diagonal, so Cauchy interlacing applies.

## References

* G. T. Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996),
  no. 2, 443–461, Theorem 6.1. The proof there for separated balls uses only disjointness and
  the absence of edges between the sets.
-/

public section

open Matrix Finset Function

namespace SimpleGraph

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (s : ι → Set V) [∀ j, DecidablePred (· ∈ s j)] [∀ j, Nonempty (s j)]

omit [Fintype ι] in
private theorem exists_separated_compression
    (hdisj : Pairwise (Disjoint on s))
    (hsep : ∀ j k, j ≠ k → ∀ v ∈ s j, ∀ w ∈ s k, ¬G.Adj v w) :
    ∃ S : Matrix V ι ℝ, Sᴴ * S = 1 ∧
      Sᴴ * G.adjMatrix ℝ * S = diagonal (fun j ↦ (G.induce (s j)).largestEigenvalue) := by
  have heig (j : ι) :=
    ((G.induce (s j)).isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  choose u hu using heig
  let x (j : ι) : s j → ℝ := u j ⟨0, Fintype.card_pos⟩
  have hunit (j : ι) : x j ⬝ᵥ x j = 1 := by
    simpa only [dotProduct, pow_two, x, (u j).norm_eq_one, one_mul]
      using (EuclideanSpace.real_norm_sq_eq (u j ⟨0, Fintype.card_pos⟩)).symm
  have hx (j : ι) : (G.induce (s j)).adjMatrix ℝ *ᵥ x j =
      (G.induce (s j)).largestEigenvalue • x j := by
    simpa only [largestEigenvalue_def, adjEigenvalues_def, x, RCLike.ofReal_real_eq_id,
      id_eq] using hu j ⟨0, Fintype.card_pos⟩
  let S : Matrix V ι ℝ := of fun v j ↦ Function.extend Subtype.val (x j) 0 v
  have hcol (j : ι) : S.col j = Function.extend Subtype.val (x j) 0 := rfl
  refine ⟨S, ?_, ?_⟩
  · ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, S, of_apply]
    rw [← dotProduct, extend_zero_dotProduct Subtype.val_injective]
    by_cases hjk : j = k
    · subst k
      simpa only [Function.comp_def, Subtype.val_injective.extend_apply, one_apply_eq] using hunit j
    · rw [one_apply_ne hjk]
      refine sum_eq_zero fun v _ ↦ ?_
      rw [Function.comp_apply, Function.extend_apply' _ _ _ ?_, Pi.zero_apply, mul_zero]
      rintro ⟨w, hw⟩
      exact Set.disjoint_left.mp (hdisj hjk) v.property (hw ▸ w.property)
  · ext j k
    rw [conjTranspose_mul_mul_apply, star_trivial, hcol, hcol,
      extend_zero_dotProduct Subtype.val_injective, mulVec_extend_zero Subtype.val_injective]
    -- Restricting the rows after multiplication is multiplication by the rectangular submatrix.
    have hrestrict : ((G.adjMatrix ℝ).submatrix id (Subtype.val : s k → V) *ᵥ x k) ∘
        (Subtype.val : s j → V) =
        ((G.adjMatrix ℝ).submatrix Subtype.val Subtype.val *ᵥ x k) := rfl
    rw [hrestrict]
    by_cases hjk : j = k
    · subst k
      rw [diagonal_apply_eq, submatrix_adjMatrix_induce, hx,
        dotProduct_smul, smul_eq_mul, hunit, mul_one]
    · have hzero : (G.adjMatrix ℝ).submatrix (Subtype.val : s j → V)
          (Subtype.val : s k → V) = 0 := by
        ext v w
        simp [adjMatrix_apply, hsep j k hjk v v.property w w.property]
      simp [hzero, diagonal_apply_ne _ hjk]

omit [DecidableEq ι] in
/-- **Separated induced subgraphs bound higher adjacency eigenvalues.** For `m` nonempty,
pairwise disjoint vertex sets with no edges between different sets, and any `i < m`, at least
one induced subgraph has largest eigenvalue at most the ambient eigenvalue of index `i`.
Consequently, a common lower bound for their largest eigenvalues is a lower bound for the
`m`-th largest eigenvalue of the ambient graph. Strict common lower bounds transfer as well. -/
theorem exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets
    (hdisj : Pairwise (Disjoint on s))
    (hsep : ∀ j k, j ≠ k → ∀ v ∈ s j, ∀ w ∈ s k, ¬G.Adj v w)
    (i : Fin (Fintype.card V)) (hi : (i : ℕ) < Fintype.card ι) :
    ∃ j, (G.induce (s j)).largestEigenvalue ≤ G.adjEigenvalues i := by
  let : DecidableEq ι := Classical.decEq ι
  obtain ⟨S, hS, hdiag⟩ := G.exists_separated_compression s hdisj hsep
  have hB := isHermitian_conjTranspose_mul_mul S (G.isHermitian_adjMatrix ℝ)
  have hmem : hB.eigenvalues₀ ⟨i, hi⟩ ∈
      Set.range (fun j ↦ (G.induce (s j)).largestEigenvalue) := by
    simpa only [← spectrum_diagonal, ← hdiag] using hB.eigenvalues₀_mem_spectrum_real ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hmem
  dsimp only at hj
  refine ⟨j, hj.le.trans ?_⟩
  rw [G.adjEigenvalues_def]
  have hint := (TauCeti.interlaces_iff.mp
    ((G.isHermitian_adjMatrix ℝ).interlaces_eigenvalues₀_conjTranspose_mul_mul hS)).2.1
  exact hint ⟨i, hi⟩ i rfl

end SimpleGraph
