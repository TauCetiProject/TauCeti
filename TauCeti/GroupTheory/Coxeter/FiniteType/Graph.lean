/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Graph

/-!
# Graphs of the finite Coxeter types

The valid D and E graphs are simply laced trees with a unique branch point.
Together with the path descriptions for the other types, this gives connectivity
of every valid type (Davis, *The Geometry and Topology of Coxeter Groups*, Table 6.1).
-/

public section

open SimpleGraph

namespace TauCeti.FiniteCoxeterType

/-- The valid D and E graphs are trees with one trivalent vertex and all edge labels three. -/
theorem isTree_and_existsUnique_degree_eq_three {t : FiniteCoxeterType} (ht : t.Valid)
    (h : (∃ n, t = D n) ∨ t = E6 ∨ t = E7 ∨ t = E8) :
    t.coxeterMatrix.graph.IsTree ∧ (∃! i, t.coxeterMatrix.graph.degree i = 3) ∧
      ∀ i j, t.coxeterMatrix.graph.Adj i j → t.coxeterMatrix i j = 3 := by
  -- The neighbor set cardinality rewrites along the matrix identifications.
  have hDyn := @DynkinType.isTree_and_existsUnique_degree_eq_three
  simp only [← ncard_neighborSet] at hDyn ⊢
  rcases h with ⟨n, rfl⟩ | rfl | rfl | rfl
  · simpa only [coxeterMatrix_D, rank_D, DynkinType.rank_D] using
      @hDyn (.D n) (by simpa using ht) (by simp) (by simp)
  · simpa only [coxeterMatrix_E6, DynkinType.coxeterMatrix_E6, rank_E6, DynkinType.rank_E6] using
      @hDyn .E6 (by simp) (by simp) (by simp)
  · simpa only [coxeterMatrix_E7, DynkinType.coxeterMatrix_E7, rank_E7, DynkinType.rank_E7] using
      @hDyn .E7 (by simp) (by simp) (by simp)
  · simpa only [coxeterMatrix_E8, DynkinType.coxeterMatrix_E8, rank_E8, DynkinType.rank_E8] using
      @hDyn .E8 (by simp) (by simp) (by simp)

/-- Every valid finite type has a connected Coxeter graph. -/
theorem connected_graph {t : FiniteCoxeterType} (ht : t.Valid) :
    t.coxeterMatrix.graph.Connected := by
  cases t with
  | D n | E6 | E7 | E8 =>
    exact (isTree_and_existsUnique_degree_eq_three ht (by simp)).1.connected
  | I m =>
    have hm := valid_I.mp ht
    simp only [coxeterMatrix_I, rank_I, CoxeterMatrix.graph_I (m := m - 2) (by omega)]
    exact connected_pathGraph_add_one 1
  | A n | B n =>
    simpa [connected_pathGraph] using (rank_pos ht).ne'
  | F4 | H3 | H4 => simp

end TauCeti.FiniteCoxeterType
