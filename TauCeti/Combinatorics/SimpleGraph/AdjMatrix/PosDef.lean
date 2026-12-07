/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The index of a graph and the generalized Cartan matrix

For a finite simple graph with at least one vertex, real adjacency matrix `A` and largest
eigenvalue (index) `θ₁`, the generalized Cartan matrix `2I - A` (`SimpleGraph.graphCartanMatrix`)
is positive definite exactly when `θ₁ < 2`, and positive semidefinite exactly when `θ₁ ≤ 2`.
These are the case `c = 2` of `SimpleGraph.largestEigenvalue_lt_iff_posDef` and
`SimpleGraph.largestEigenvalue_le_iff_posSemidef`, which rest on the sorted spectrum of the shift
`c • 1 - A` (`Matrix.IsHermitian.posDef_smul_one_sub_iff`,
`Matrix.IsHermitian.posSemidef_smul_one_sub_iff`, through
`Matrix.IsHermitian.eigenvalues₀_neg` and `Matrix.IsHermitian.eigenvalues₀_add_smul_one`).
Likewise `θ₁ = 2` exactly when `2I - A` is positive semidefinite and singular, the case `c = 2`
of `SimpleGraph.largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero`.

Positive definiteness of `2I - A` does not depend on the ordered field: over `ℝ` it is the same
condition as over `ℚ`, where the classification of the Dynkin diagrams
(`SimpleGraph.posDef_graphCartanMatrix_iff`) is stated. This is the case of `2I - A` of
`TauCeti.Matrix.posDef_map_ratCast_iff` for rational matrices.

## Main results

* `SimpleGraph.largestEigenvalue_lt_two_iff_posDef`,
  `SimpleGraph.largestEigenvalue_le_two_iff_posSemidef`: `θ₁ < 2` exactly when `2I - A` is
  positive definite, and `θ₁ ≤ 2` exactly when it is positive semidefinite.
* `SimpleGraph.largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero`: `θ₁ = 2` exactly when
  `2I - A` is positive semidefinite and singular.
* `SimpleGraph.posDef_graphCartanMatrix_iff_posDef_rat`: `2I - A` is positive definite over a
  linearly ordered field exactly when it is positive definite over `ℚ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), proof of
  Theorem 3.1.3, p. 34.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Nonempty V]

/-- **The index is less than two exactly when `2I - A` is positive definite**, for every finite
simple graph with at least one vertex. -/
theorem largestEigenvalue_lt_two_iff_posDef :
    G.largestEigenvalue < 2 ↔ (G.graphCartanMatrix ℝ).PosDef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_lt_iff_posDef]

/-- **The index is at most two exactly when `2I - A` is positive semidefinite**, for every finite
simple graph with at least one vertex. -/
theorem largestEigenvalue_le_two_iff_posSemidef :
    G.largestEigenvalue ≤ 2 ↔ (G.graphCartanMatrix ℝ).PosSemidef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_le_iff_posSemidef]

/-- **The index is two exactly when `2I - A` is positive semidefinite and singular**, for every
finite simple graph with at least one vertex. -/
theorem largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero :
    G.largestEigenvalue = 2 ↔
      (G.graphCartanMatrix ℝ).PosSemidef ∧ (G.graphCartanMatrix ℝ).det = 0 := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix,
    largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero]

omit [Fintype V] [Nonempty V] in
/-- **Positive definiteness of `2I - A` does not depend on the ordered field**: over every linearly
ordered field whose order is the star order, in particular over `ℝ`, the matrix `2I - A` is
positive definite exactly when it is positive definite over `ℚ`. -/
theorem posDef_graphCartanMatrix_iff_posDef_rat [Finite V] {K : Type*} [Field K] [LinearOrder K]
    [StarRing K] [StarOrderedRing K] :
    (G.graphCartanMatrix K).PosDef ↔ (G.graphCartanMatrix ℚ).PosDef := by
  rw [← G.graphCartanMatrix_map (Rat.castHom K), Rat.coe_castHom]
  exact TauCeti.Matrix.posDef_map_ratCast_iff

end SimpleGraph
