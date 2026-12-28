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
effective resistance apply. Its Laplacian is the same multiple of the graph Laplacian. In
particular, values at the three corners and a right-hand side at the other vertices of `V_m`
determine a unique solution of the level-`m` Poisson equation; these level solutions are the
finite approximations to the Dirichlet problem for the Laplacian on the gasket. Consequently a
function on `V_m` is determined by its corner values and its Laplacian of level `m`
(`eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq`), and a function on the union `V_*` of the
`V_m` by its corner values and its Laplacians at all levels
(`eqOn_vertexSet_of_levelNetwork_laplacian_mulVec_eq`). At level `0` the
network is the complete graph on the three corners with unit conductances (`levelNetwork_zero`).

See J. Kigami, *Harmonic calculus on p.c.f. self-similar sets* (1993), Example 8.2.
-/

public section

noncomputable section

open Set
open scoped Matrix NNReal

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
  fin_cases k <;> fin_cases l <;> simp [Fin.exists_fin_succ, corner_injective.eq_iff]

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

/-- The Laplacian of the level network at a vertex `x` is `(5/3)^m` times the sum of the
differences `f x - f y` over the neighbours `y` of `x`, the vertices `y` with `s(x, y)` an edge of
level `m`. -/
theorem levelNetwork_laplacian_mulVec_apply (m : ℕ) [DecidableEq ↥(vertices m)]
    (f : ↥(vertices m) → ℝ) (x : ↥(vertices m)) :
    ((levelNetwork m).laplacian *ᵥ f) x =
      (5 / 3 : ℝ) ^ m * ∑ y with s(x.val, y.val) ∈ edges m, (f x - f y) := by
  rw [ElectricalNetwork.laplacian_mulVec_apply]
  simp only [levelNetwork_cond, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- **The Dirichlet problem for Poisson's equation at level `m`.** For any values `φ` and any
right-hand side `ρ` on `V_m`, there is exactly one function on `V_m` equal to `φ` at the corners
`V₀` whose Laplacian in `levelNetwork m` equals `ρ` at every vertex of `V_m` outside `V₀`. -/
theorem existsUnique_levelNetwork_laplacian_mulVec_eq (m : ℕ) [DecidableEq ↥(vertices m)]
    (φ ρ : ↥(vertices m) → ℝ) :
    ∃! g : ↥(vertices m) → ℝ, (∀ x : ↥(vertices m), ↑x ∈ vertices 0 → g x = φ x) ∧
      ∀ x : ↥(vertices m), ↑x ∉ vertices 0 → ((levelNetwork m).laplacian *ᵥ g) x = ρ x :=
  (levelNetwork m).existsUnique_eqOn_laplacian_mulVec_eq
    (B := {x : ↥(vertices m) | (x : Plane) ∈ vertices 0})
    (fun v ↦ ⟨⟨corner 0, corner_mem_vertices m 0⟩, corner_mem_vertices 0 0,
      (connected_levelNetwork m).preconnected v _⟩) φ ρ

/-- **Uniqueness at one level.** Two functions that agree at the corners and whose Laplacians of
level `m` agree outside the corners agree on `V_m`. -/
theorem eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq {m : ℕ} {f g : Plane → ℝ}
    (h₀ : EqOn f g (vertices 0))
    (h : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x =
        ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x) : EqOn f g (vertices m) := by
  classical
  exact fun x hx ↦ congrFun ((existsUnique_levelNetwork_laplacian_mulVec_eq m (fun y ↦ g y)
    ((levelNetwork m).laplacian *ᵥ fun y ↦ g y)).unique (y₁ := fun y ↦ f y) (y₂ := fun y ↦ g y)
    ⟨fun _ hy ↦ h₀ hy, h⟩ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩) ⟨x, hx⟩

/-- **Uniqueness on the vertices.** Two functions with the same corner values whose Laplacians
agree at every level outside the corners agree on `V_*`. -/
theorem eqOn_vertexSet_of_levelNetwork_laplacian_mulVec_eq {f g : Plane → ℝ}
    (hc : ∀ i, f (corner i) = g (corner i))
    (h : ∀ (m : ℕ) (x : ↥(vertices m)), (x : Plane) ∉ vertices 0 →
      ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x =
        ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x) : EqOn f g vertexSet := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  refine eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq (fun y hy ↦ ?_) (h m) hm
  obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hy
  exact hc i

end TauCeti.SierpinskiGasket
