/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance

/-!
# Electrical networks on the Sierpiński gasket

The factor `(5/3)^m` in the renormalised energy is the common conductance of the edges
of `levelNetwork m`. Its graph is connected, so the finite network Dirichlet problem and
effective resistance apply. Its Laplacian is the same multiple of the graph Laplacian.

See J. Kigami, *Harmonic calculus on p.c.f. self-similar sets* (1993), Example 8.2.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.SierpinskiGasket

open Classical in
/-- The level network with conductance `(5/3)^m` on each side of a level-`m` cell. -/
def levelNetwork (m : ℕ) : ElectricalNetwork ↥(vertices m) :=
  (levelGraph m).unitNetwork.reweight fun _ ↦ (5 / 3 : ℝ≥0) ^ m

/-- Conductance is supported exactly on the unordered edges. -/
@[simp]
theorem levelNetwork_cond (m : ℕ) (x y : ↥(vertices m)) :
    (levelNetwork m).cond x y = if s(x.val, y.val) ∈ edges m then (5 / 3 : ℝ) ^ m else 0 := by
  simp [levelNetwork, mul_ite]

@[simp↓]
theorem levelNetwork_cond_self (m : ℕ) (x : ↥(vertices m)) :
    (levelNetwork m).cond x x = 0 := by
  rw [levelNetwork_cond, ite_eq_right]
  exact fun h ↦ not_isDiag_of_mem_edges h (Sym2.mk_isDiag_iff.mpr rfl)

/-- Renormalisation preserves the underlying level graph. -/
@[simp]
theorem levelNetwork_graph (m : ℕ) : (levelNetwork m).graph = levelGraph m := by
  ext x y
  rw [ElectricalNetwork.graph_adj, levelNetwork_cond]
  split_ifs with h
  · exact iff_of_true ⟨(levelGraph_adj.mpr h).ne, by positivity⟩ (levelGraph_adj.mpr h)
  · simp [h]

/-- Every level network is connected. -/
theorem connected_levelNetwork (m : ℕ) : (levelNetwork m).graph.Connected := by
  rw [levelNetwork_graph]
  exact connected_levelGraph m

/-- The network Laplacian is the renormalised graph Laplacian. -/
theorem levelNetwork_laplacian (m : ℕ) [DecidableEq ↥(vertices m)]
    [DecidableRel (levelGraph m).Adj] :
    (levelNetwork m).laplacian = (5 / 3 : ℝ) ^ m • (levelGraph m).lapMatrix ℝ := by
  unfold levelNetwork
  rw [ElectricalNetwork.laplacian_reweight_const, SimpleGraph.laplacian_unitNetwork]
  simp
  -- The graph was given classical decidability inside the network construction.
  congr 1

end TauCeti.SierpinskiGasket
