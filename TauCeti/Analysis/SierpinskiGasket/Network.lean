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
effective resistance apply. Its Laplacian is the same multiple of the graph Laplacian. At level
`0` it is the complete graph on the three corners with unit conductances (`levelNetwork_zero`).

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
  simp

/-- Renormalisation preserves the underlying level graph. -/
@[simp]
theorem levelNetwork_graph (m : ℕ) : (levelNetwork m).graph = levelGraph m := by
  unfold levelNetwork
  rw [ElectricalNetwork.graph_reweight_of_pos, SimpleGraph.graph_unitNetwork]
  intro e _
  positivity

/-- The level-`0` network is the complete graph on the three corners with unit conductances. -/
theorem levelNetwork_zero : levelNetwork 0 = (⊤ : SimpleGraph ↥(vertices 0)).unitNetwork := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨k, rfl⟩ := mem_vertices_zero.1 hx
  obtain ⟨l, rfl⟩ := mem_vertices_zero.1 hy
  fin_cases k <;> fin_cases l <;> simp [Fin.exists_fin_succ]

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
