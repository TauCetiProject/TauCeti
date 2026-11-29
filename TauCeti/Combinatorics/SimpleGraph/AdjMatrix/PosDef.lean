/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The largest adjacency eigenvalue and positive definiteness

For a finite simple graph with real adjacency matrix `A` and largest eigenvalue `θ₁`, and a real
number `c`, the matrix `c I - A` is positive definite exactly when `θ₁ < c`, and positive
semidefinite exactly when `θ₁ ≤ c`: its quadratic form is `c ‖x‖² - xᵀ A x`, which the Rayleigh
bound `xᵀ A x ≤ θ₁ ‖x‖²` controls, with equality at an eigenvector of `θ₁`. For `c = 2` this
is the generalized Cartan matrix `2I - A` of the graph (`SimpleGraph.graphCartanMatrix`).

## Main results

* `SimpleGraph.exists_adjMatrix_mulVec_eq_largestEigenvalue_smul`: `θ₁` has a nonzero real
  eigenvector.
* `SimpleGraph.largestEigenvalue_lt_iff_posDef`,
  `SimpleGraph.largestEigenvalue_le_iff_posSemidef`: `θ₁ < c` exactly when `c I - A` is positive
  definite, and `θ₁ ≤ c` exactly when it is positive semidefinite.
* `SimpleGraph.largestEigenvalue_lt_two_iff_posDef`,
  `SimpleGraph.largestEigenvalue_le_two_iff_posSemidef`: the case `c = 2`, for `2I - A`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), proof of
  Theorem 3.1.3, p. 34.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Nonempty V]

/-- The largest adjacency eigenvalue has a nonzero real eigenvector. -/
theorem exists_adjMatrix_mulVec_eq_largestEigenvalue_smul :
    ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = G.largestEigenvalue • x := by
  obtain ⟨u, hu⟩ := (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  refine ⟨u ⟨0, Fintype.card_pos⟩, fun h ↦ u.orthonormal.ne_zero ⟨0, Fintype.card_pos⟩ ?_, ?_⟩
  · exact (WithLp.ofLp_eq_zero 2).1 h
  · simpa [largestEigenvalue_def, adjEigenvalues_def] using hu ⟨0, Fintype.card_pos⟩

/-- The largest adjacency eigenvalue is less than `c` exactly when `c I - A` is positive
definite. -/
theorem largestEigenvalue_lt_iff_posDef (c : ℝ) :
    G.largestEigenvalue < c ↔ (c • 1 - G.adjMatrix ℝ).PosDef := by
  have hherm := (IsHermitian.smul isHermitian_one (IsSelfAdjoint.all c)).sub
    (G.isHermitian_adjMatrix ℝ)
  -- The quadratic form of `c I - A` is `c ‖x‖² - xᵀ A x`.
  simp only [posDef_iff_dotProduct_mulVec, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine ⟨fun h ↦ ⟨hherm, fun x hx ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · have hpos : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.2 hx
    nlinarith [G.dotProduct_mulVec_adjMatrix_le x]
  · obtain ⟨x, hx, hAx⟩ := G.exists_adjMatrix_mulVec_eq_largestEigenvalue_smul
    have := h hx
    rw [hAx, dotProduct_smul, smul_eq_mul, ← sub_mul] at this
    exact sub_pos.1 (pos_of_mul_pos_left this (by simpa using dotProduct_star_self_nonneg x))

/-- The largest adjacency eigenvalue is at most `c` exactly when `c I - A` is positive
semidefinite. -/
theorem largestEigenvalue_le_iff_posSemidef (c : ℝ) :
    G.largestEigenvalue ≤ c ↔ (c • 1 - G.adjMatrix ℝ).PosSemidef := by
  have hherm := (IsHermitian.smul isHermitian_one (IsSelfAdjoint.all c)).sub
    (G.isHermitian_adjMatrix ℝ)
  simp only [posSemidef_iff_dotProduct_mulVec, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine ⟨fun h ↦ ⟨hherm, fun x ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · have hnn : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    nlinarith [G.dotProduct_mulVec_adjMatrix_le x]
  · obtain ⟨x, hx, hAx⟩ := G.exists_adjMatrix_mulVec_eq_largestEigenvalue_smul
    have := h x
    rw [hAx, dotProduct_smul, smul_eq_mul, ← sub_mul] at this
    exact sub_nonneg.1
      (nonneg_of_mul_nonneg_left this (by simpa using dotProduct_star_self_pos_iff.2 hx))

/-- **The index is less than two exactly when `2I - A` is positive definite**, for every graph on
a nonempty vertex type. -/
theorem largestEigenvalue_lt_two_iff_posDef :
    G.largestEigenvalue < 2 ↔ (G.graphCartanMatrix ℝ).PosDef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_lt_iff_posDef]

/-- **The index is at most two exactly when `2I - A` is positive semidefinite**, for every graph
on a nonempty vertex type. -/
theorem largestEigenvalue_le_two_iff_posSemidef :
    G.largestEigenvalue ≤ 2 ↔ (G.graphCartanMatrix ℝ).PosSemidef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_le_iff_posSemidef]

end SimpleGraph
