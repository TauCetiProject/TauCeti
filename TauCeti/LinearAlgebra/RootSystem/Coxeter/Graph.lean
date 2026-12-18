/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
public import TauCeti.GroupTheory.Coxeter.Graph
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.UniqueBranch

/-!
# Coxeter graphs of Cartan matrices

For any square integer matrix, the Coxeter graph agrees with the diagram joining
distinct indices when both entries of the transposed pair are nonzero.
For the valid simply laced types other than A, it gives a tree
with a unique trivalent vertex and label three on each edge, as in Davis,
*The Geometry and Topology of Coxeter Groups*, Table 6.1.
-/

public section

open SimpleGraph TauCeti

/-- The Coxeter graph of an integer matrix is its diagram, even when the zero
pattern is asymmetric or some off-diagonal products give infinite orders. -/
theorem Matrix.graph_coxeterMatrixOfGeneralizedCartanMatrix {B : Type*} [DecidableEq B]
    (A : Matrix B B ℤ) : (coxeterMatrixOfGeneralizedCartanMatrix A).graph = diagramGraph A := by
  ext i j
  rw [CoxeterMatrix.graph_adj, diagramGraph_adj]
  refine and_congr_right fun hij ↦ ?_
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne A hij, ← mul_ne_zero_iff]
  split_ifs with h
  · exact not_congr coxeterOrder_eq_two_iff
  · omega

namespace TauCeti.DynkinType

/-- Forgetting edge labels gives the undirected Cartan diagram in every rank. -/
theorem graph_coxeterMatrix (t : DynkinType) :
    t.coxeterMatrix.graph = diagramGraph t.cartanMatrix := by
  rw [coxeterMatrix_eq_coxeterMatrixOfGeneralizedCartanMatrix,
    Matrix.graph_coxeterMatrixOfGeneralizedCartanMatrix]

/-- The Coxeter graph of a valid simply laced Dynkin type other than A is a tree
with a unique trivalent vertex and label three on every edge. -/
theorem isTree_and_existsUnique_degree_eq_three {d : DynkinType} (hd : d.Valid)
    (hs : d.IsSimplyLaced) (ha : d ≠ .A d.rank) :
    d.coxeterMatrix.graph.IsTree ∧ (∃! i, d.coxeterMatrix.graph.degree i = 3) ∧
      ∀ i j, d.coxeterMatrix.graph.Adj i j → d.coxeterMatrix i j = 3 := by
  -- Counting neighbors avoids transporting the degree's Fintype instance.
  simp only [← ncard_neighborSet, graph_coxeterMatrix]
  refine ⟨d.isFiniteType_cartanMatrix.isTree_diagramGraph
    (connected_diagramGraph_cartanMatrix hd), ?_, fun i j hij ↦ ?_⟩
  · simpa only [ncard_neighborSet] using existsUnique_degree_eq_three hd hs ha
  · rw [coxeterMatrix_apply_of_isSimplyLaced
      ((isSimplyLaced_cartanMatrix_iff_of_valid hd).mpr hs) hij.ne,
      ite_eq_right (diagramGraph_adj.mp hij).2.1]

end TauCeti.DynkinType
