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
import TauCeti.LinearAlgebra.RootSystem.FiniteType.TypeA

/-!
# Coxeter graphs of Cartan matrices

For any square integer matrix, the Coxeter graph agrees with the diagram joining
distinct indices when both entries of the transposed pair are nonzero.
The Coxeter graph of every valid Dynkin type is a tree.
For simply laced Dynkin types every edge has label three.
For valid D and E types the Cartan diagram and the Coxeter graph are
trees with a unique trivalent vertex, as in Davis,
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

/-- The Coxeter graph of every valid Dynkin type is a tree. -/
theorem isTree_graph_coxeterMatrix {d : DynkinType} (hd : d.Valid) :
    d.coxeterMatrix.graph.IsTree := by
  rw [graph_coxeterMatrix]
  exact d.isFiniteType_cartanMatrix.isTree_diagramGraph (connected_diagramGraph_cartanMatrix hd)

/-- Every edge of a simply laced Dynkin type has label three. -/
theorem coxeterMatrix_apply_eq_three_of_adj {d : DynkinType} (hs : d.IsSimplyLaced)
    {i j : Fin d.rank} (hij : d.coxeterMatrix.graph.Adj i j) : d.coxeterMatrix i j = 3 := by
  rw [graph_coxeterMatrix] at hij
  rw [coxeterMatrix_apply_of_isSimplyLaced
    (d.isSimplyLaced_cartanMatrix_iff.mpr (.inl hs)) hij.ne,
    ite_eq_right (diagramGraph_adj.mp hij).2.1]

/-- In a valid simply laced Dynkin diagram other than A there is exactly one
vertex of degree three. -/
theorem existsUnique_degree_diagramGraph_cartanMatrix_eq_three {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (ha : t ≠ A t.rank) :
    ∃! i, (diagramGraph t.cartanMatrix).degree i = 3 := by
  have hf := t.isFiniteType_cartanMatrix
  have hc := connected_diagramGraph_cartanMatrix ht
  have hsl := (isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hs
  suffices ∃ i, (diagramGraph t.cartanMatrix).degree i = 3 by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi, fun _ hj ↦ hf.eq_of_degree_eq_three hsl hc hj hi⟩
  by_contra! h
  have hdeg (i) : (diagramGraph t.cartanMatrix).degree i ≤ 2 :=
    Nat.le_of_lt_succ (lt_of_le_of_ne (hf.degree_le_three i) (h i))
  obtain ⟨e, he⟩ := hf.exists_equiv_forall_eq_cartanMatrix_A hc hsl hdeg
  have hv : (A (Fintype.card (Fin t.rank))).Valid := by simpa using Nat.succ_le_of_lt (rank_pos ht)
  exact ha (by simpa using eq_of_valid_of_cartanMatrix_eq ht hv e he)

/-- The Coxeter graph of a valid simply laced Dynkin type other than A is a tree
with a unique trivalent vertex. -/
theorem isTree_and_existsUnique_degree_eq_three {d : DynkinType} (hd : d.Valid)
    (hs : d.IsSimplyLaced) (ha : d ≠ .A d.rank) :
    d.coxeterMatrix.graph.IsTree ∧ ∃! i, d.coxeterMatrix.graph.degree i = 3 := by
  refine ⟨isTree_graph_coxeterMatrix hd, ?_⟩
  -- Counting neighbors avoids transporting the degree's Fintype instance.
  simpa only [← ncard_neighborSet, graph_coxeterMatrix] using
    existsUnique_degree_diagramGraph_cartanMatrix_eq_three hd hs ha

end TauCeti.DynkinType
