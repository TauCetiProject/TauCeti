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

The isomorphism `TauCeti.DynkinType.graphIsoToFiniteCoxeterType` identifies the
Coxeter graphs before and after forgetting edge orientations.
Every valid finite Coxeter type has a tree as its graph. All edges in A, D and E
have label three, and the valid D and E graphs have a unique branch point
(Davis, *The Geometry and Topology of Coxeter Groups*, Table 6.1).
-/

public section

open SimpleGraph

namespace TauCeti.DynkinType

/-- Forgetting the orientation of a Dynkin diagram preserves its Coxeter graph. -/
def graphIsoToFiniteCoxeterType (t : DynkinType) :
    t.coxeterMatrix.graph ≃g t.toFiniteCoxeterType.coxeterMatrix.graph :=
  t.coxeterMatrix.graphIso (finCongr t.rank_toFiniteCoxeterType.symm)
    t.coxeterMatrix_toFiniteCoxeterType_apply

-- Match the graph isomorphism before simp reduces its source and target matrices.
@[simp↓] theorem graphIsoToFiniteCoxeterType_apply (t : DynkinType) (i : Fin t.rank) :
    t.graphIsoToFiniteCoxeterType i = finCongr t.rank_toFiniteCoxeterType.symm i :=
  t.coxeterMatrix.graphIso_apply _ t.coxeterMatrix_toFiniteCoxeterType_apply i

end TauCeti.DynkinType

namespace TauCeti.FiniteCoxeterType

/-- Every edge of an A, D or E diagram has label three, even in low ranks. -/
theorem coxeterMatrix_apply_eq_three_of_adj {t : FiniteCoxeterType}
    (h : (∃ n, t = A n) ∨ (∃ n, t = D n) ∨ t = E6 ∨ t = E7 ∨ t = E8)
    {i j : Fin t.rank} (hij : t.coxeterMatrix.graph.Adj i j) : t.coxeterMatrix i j = 3 := by
  obtain ⟨d, hs, rfl⟩ : ∃ d : DynkinType, d.IsSimplyLaced ∧ d.toFiniteCoxeterType = t := by
    rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl | rfl
    · exact ⟨.A n, by simp⟩
    · exact ⟨.D n, by simp⟩
    · exact ⟨.E6, by simp⟩
    · exact ⟨.E7, by simp⟩
    · exact ⟨.E8, by simp⟩
  obtain ⟨i, rfl⟩ := d.graphIsoToFiniteCoxeterType.surjective i
  obtain ⟨j, rfl⟩ := d.graphIsoToFiniteCoxeterType.surjective j
  simp only [DynkinType.graphIsoToFiniteCoxeterType_apply, finCongr_apply,
    d.coxeterMatrix_toFiniteCoxeterType_apply]
  exact DynkinType.coxeterMatrix_apply_eq_three_of_adj hs
    (d.graphIsoToFiniteCoxeterType.map_adj_iff.mp hij)

/-- The Coxeter graph of every valid finite Coxeter type is a tree. -/
theorem isTree_graph {t : FiniteCoxeterType} (ht : t.Valid) :
    t.coxeterMatrix.graph.IsTree := by
  cases t with
  | H3 | H4 => simp
  | I m =>
    have hm := valid_I.mp ht
    simp [CoxeterMatrix.graph_I (m := m - 2) (by omega)]
  | _ =>
    obtain ⟨d, hd, he⟩ := (exists_valid_toFiniteCoxeterType_eq_iff ht).mpr (by simp)
    rw [← he]
    exact d.graphIsoToFiniteCoxeterType.isTree_iff.mp (DynkinType.isTree_graph_coxeterMatrix hd)

/-- The valid D and E graphs are trees with one trivalent vertex. -/
theorem isTree_and_existsUnique_degree_eq_three {t : FiniteCoxeterType} (ht : t.Valid)
    (h : (∃ n, t = D n) ∨ t = E6 ∨ t = E7 ∨ t = E8) :
    t.coxeterMatrix.graph.IsTree ∧ ∃! i, t.coxeterMatrix.graph.degree i = 3 := by
  refine ⟨isTree_graph ht, ?_⟩
  obtain ⟨d, hd, rfl⟩ := (exists_valid_toFiniteCoxeterType_eq_iff ht).mpr (by
    rcases h with ⟨n, rfl⟩ | rfl | rfl | rfl <;> simp)
  have hs : d.IsSimplyLaced ∧ d ≠ .A d.rank := by cases d <;> simp_all
  rw [d.graphIsoToFiniteCoxeterType.bijective.existsUnique_iff]
  simpa only [d.graphIsoToFiniteCoxeterType.degree_eq] using
    (DynkinType.isTree_and_existsUnique_degree_eq_three hd hs.1 hs.2).2

/-- Every valid finite type has a connected Coxeter graph. -/
theorem connected_graph {t : FiniteCoxeterType} (ht : t.Valid) :
    t.coxeterMatrix.graph.Connected :=
  (isTree_graph ht).connected

end TauCeti.FiniteCoxeterType
