/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The closed dual graph of a configuration on `ℤ²`

The dual lattice of `ℤ²` is the lattice translated by `(1/2, 1/2)`; we label its point
`u + (1/2, 1/2)` by `u`, so that the dual lattice is again `TauCeti.latticeGraph 2`. Every dual
edge crosses exactly one primal edge, at their common midpoint: the dual edge from `u` to
`u + eᵢ` crosses the primal edge from `u + eᵢ` to `u + (1, 1)`. This primal edge is
`Sym2.latticeDualCrossedEdge`, and `Sym2.bijOn_latticeDualCrossedEdge` says that crossing is a
bijection from the edges of the lattice onto themselves.

For a configuration `G`, a graph on `ℤ²` whose edges are the open ones, the closed dual graph
`SimpleGraph.closedDualGraph G` has the dual edges whose crossed primal edge is closed, that is,
not an edge of `G`. Closing more primal edges opens more dual edges, so it is antitone in `G`.

The ray edges `TauCeti.rayEdges` are the dual edges from `(k, -1)` to `(k, 0)` for `k ≥ 0`: they
cross the primal edges from `(k, 0)` to `(k + 1, 0)`, which cover the half-line
`{(t, 0) : t > 0}`. A closed walk `c` in a graph on `ℤ²` surrounds the origin,
`SimpleGraph.Walk.Surrounds c`, when it uses an odd number of ray edges, counted with
multiplicity. For a cycle, a simple closed polygon of the plane around the dual points, this is
the parity test for the origin to lie inside: the half-line from the origin meets the polygon an
odd number of times. The definition is combinatorial and invariant under reversing, rotating and
transferring the walk.

The boundary of the unit square centred at a point `x` is the closed dual walk
`TauCeti.dualSquare x`. It is a cycle, it surrounds the origin exactly when `x = 0`, and it lies
in the closed dual graph of `G` exactly when no edge of `G` joins `x` to a lattice neighbour. In
particular, if no open lattice edge leaves the origin, a cycle of the closed dual graph surrounds
the origin. These are the objects of the planar duality behind Peierls's argument, which bounds
the critical probability of bond percolation on `ℤ²`.

## Main definitions

* `Sym2.latticeDualCrossedEdge` — the primal edge crossed by a dual edge of `ℤ²`;
* `SimpleGraph.closedDualGraph G` — the closed dual graph of a configuration `G` on `ℤ²`;
* `TauCeti.rayEdges` — the dual edges crossing the positive horizontal half-line;
* `SimpleGraph.Walk.Surrounds` — a closed walk uses an odd number of ray edges;
* `TauCeti.dualSquare x` — the boundary of the unit square centred at `x`, as a closed dual walk.

## Main results

* `Sym2.bijOn_latticeDualCrossedEdge` — every edge of `ℤ²` is crossed by exactly one dual edge;
* `SimpleGraph.closedDualGraph_bot`, `SimpleGraph.closedDualGraph_latticeGraph` — when every edge
  is closed the closed dual graph is the whole lattice, and when every edge is open it is empty;
* `SimpleGraph.closedDualGraph_anti` — the closed dual graph is antitone in the configuration;
* `TauCeti.isCycle_dualSquare`, `TauCeti.surrounds_dualSquare_iff` — the square around `x` is a
  cycle, and it surrounds the origin exactly when `x = 0`;
* `TauCeti.forall_mem_edges_dualSquare_mem_edgeSet_closedDualGraph_iff` — the square around `x`
  lies in the closed dual graph of `G` iff no edge of `G` joins `x` to a lattice neighbour;
* `TauCeti.exists_isCycle_surrounds_of_forall_not_adj` — if no edge of `G` joins the origin to a
  lattice neighbour, some cycle of the closed dual graph of `G` surrounds the origin.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, p. 41 and
  Figure 3.1, p. 42.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018, p. 3 and
  Figure 2.
-/

public section

open SimpleGraph TauCeti

private theorem one_eq_single_add_single : (1 : Fin 2 → ℤ) = Pi.single 0 1 + Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

private theorem single_le_one (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℤ) ≤ 1 := by
  intro j
  by_cases h : j = i <;> simp [h]

private theorem exists_one_sub_single (i : Fin 2) :
    ∃ j, (1 : Fin 2 → ℤ) - Pi.single i 1 = Pi.single j 1 := by
  fin_cases i
  · exact ⟨1, by rw [one_eq_single_add_single]; simp⟩
  · exact ⟨0, by rw [one_eq_single_add_single]; simp⟩

namespace Sym2

/-- The primal edge crossed by a dual edge of `ℤ²`. The dual edge from `u` to `u + eᵢ`, that is
from `u + (1/2, 1/2)` to `u + eᵢ + (1/2, 1/2)` in the plane, crosses the primal edge from
`u + eᵢ` to `u + (1, 1)` at its midpoint. In terms of the coordinatewise maximum and minimum of
the endpoints, the dual edge from `u` to `v` crosses the edge from `u ⊔ v` to `u ⊓ v + (1, 1)`;
the value on pairs that are not lattice edges is irrelevant. -/
def latticeDualCrossedEdge : Sym2 (Fin 2 → ℤ) → Sym2 (Fin 2 → ℤ) :=
  Sym2.lift ⟨fun u v => s(u ⊔ v, u ⊓ v + 1), fun u v => by dsimp only; rw [sup_comm, inf_comm]⟩

theorem latticeDualCrossedEdge_mk (u v : Fin 2 → ℤ) :
    latticeDualCrossedEdge s(u, v) = s(u ⊔ v, u ⊓ v + 1) :=
  lift_mk _ u v

/-- The dual edge from `u` to `u + eᵢ` crosses the primal edge from `u + eᵢ` to `u + (1, 1)`. -/
@[simp]
theorem latticeDualCrossedEdge_mk_add_single (u : Fin 2 → ℤ) (i : Fin 2) :
    latticeDualCrossedEdge s(u, u + Pi.single i 1) = s(u + Pi.single i 1, u + 1) := by
  have h : u ≤ u + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  rw [latticeDualCrossedEdge_mk, sup_eq_right.2 h, inf_eq_left.2 h]

/-- The inverse of `Sym2.latticeDualCrossedEdge` on the edges of the lattice: the primal edge
from `a` to `b` is crossed by the dual edge from `a ⊔ b - (1, 1)` to `a ⊓ b`. -/
private def uncrossedEdge : Sym2 (Fin 2 → ℤ) → Sym2 (Fin 2 → ℤ) :=
  Sym2.lift ⟨fun a b => s(a ⊔ b - 1, a ⊓ b), fun a b => by dsimp only; rw [sup_comm, inf_comm]⟩

private theorem uncrossedEdge_mk_add_single (u : Fin 2 → ℤ) (i : Fin 2) :
    uncrossedEdge s(u, u + Pi.single i 1) = s(u + Pi.single i 1 - 1, u) := by
  have h : u ≤ u + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  simp only [uncrossedEdge, lift_mk, sup_eq_right.2 h, inf_eq_left.2 h]

/-- Each edge from `u` to `u + eᵢ` of `ℤ²` is also the edge from `u + eᵢ - (1, 1)` to
`u + eᵢ - (1, 1) + eⱼ`, where `j ≠ i`. -/
private theorem exists_add_single_sub_one (u : Fin 2 → ℤ) (i : Fin 2) :
    ∃ j, u = u + Pi.single i 1 - 1 + Pi.single j 1 := by
  obtain ⟨j, hj⟩ := exists_one_sub_single i
  exact ⟨j, by rw [← hj]; abel⟩

/-- Crossing maps the edges of `ℤ²` bijectively onto themselves: every edge of the lattice is
crossed by exactly one dual edge. -/
theorem bijOn_latticeDualCrossedEdge :
    Set.BijOn latticeDualCrossedEdge (latticeGraph 2).edgeSet (latticeGraph 2).edgeSet := by
  have hmaps :
      Set.MapsTo latticeDualCrossedEdge (latticeGraph 2).edgeSet (latticeGraph 2).edgeSet := by
    intro e he
    obtain ⟨u, i, rfl⟩ := mem_edgeSet_latticeGraph_iff.1 he
    obtain ⟨j, hj⟩ := exists_one_sub_single i
    rw [latticeDualCrossedEdge_mk_add_single, mem_edgeSet_latticeGraph_iff]
    exact ⟨u + Pi.single i 1, j, by rw [add_assoc, ← hj, add_sub_cancel]⟩
  refine Set.InvOn.bijOn (f' := uncrossedEdge) ⟨fun e he => ?_, fun e he => ?_⟩ hmaps
    fun e he => ?_
  · obtain ⟨u, i, rfl⟩ := mem_edgeSet_latticeGraph_iff.1 he
    have h : u + Pi.single i 1 ≤ u + 1 := add_le_add_right (single_le_one i) u
    simp only [latticeDualCrossedEdge_mk_add_single, uncrossedEdge, lift_mk, sup_eq_right.2 h,
      inf_eq_left.2 h, add_sub_cancel_right]
  · obtain ⟨u, i, rfl⟩ := mem_edgeSet_latticeGraph_iff.1 he
    obtain ⟨j, hj⟩ := exists_add_single_sub_one u i
    have h := latticeDualCrossedEdge_mk_add_single (u + Pi.single i 1 - 1) j
    rw [← hj, sub_add_cancel] at h
    rw [uncrossedEdge_mk_add_single, h]
  · obtain ⟨u, i, rfl⟩ := mem_edgeSet_latticeGraph_iff.1 he
    obtain ⟨j, hj⟩ := exists_add_single_sub_one u i
    rw [uncrossedEdge_mk_add_single, mem_edgeSet_latticeGraph_iff]
    exact ⟨_, j, by rw [← hj]⟩

end Sym2

namespace SimpleGraph

variable {G H : SimpleGraph (Fin 2 → ℤ)} {u v : Fin 2 → ℤ}

/-- The closed dual graph of a configuration `G` on `ℤ²`: its edges are the dual edges whose
crossed primal edge `Sym2.latticeDualCrossedEdge` is not an edge of `G`. Labelling the dual point
`u + (1/2, 1/2)` by `u`, the points `u` and `u + eᵢ` are adjacent when `G` has no edge from
`u + eᵢ` to `u + (1, 1)`. -/
def closedDualGraph (G : SimpleGraph (Fin 2 → ℤ)) : SimpleGraph (Fin 2 → ℤ) :=
  (latticeGraph 2).deleteEdges (Sym2.latticeDualCrossedEdge ⁻¹' G.edgeSet)

theorem closedDualGraph_adj :
    (closedDualGraph G).Adj u v ↔ (latticeGraph 2).Adj u v ∧ ¬G.Adj (u ⊔ v) (u ⊓ v + 1) := by
  simp [closedDualGraph, Sym2.latticeDualCrossedEdge_mk]

/-- The dual points `u` and `u + eᵢ` are adjacent in the closed dual graph of `G` exactly when
the primal edge from `u + eᵢ` to `u + (1, 1)` is closed. -/
@[simp]
theorem closedDualGraph_adj_add_single (i : Fin 2) :
    (closedDualGraph G).Adj u (u + Pi.single i 1) ↔ ¬G.Adj (u + Pi.single i 1) (u + 1) := by
  rw [closedDualGraph, deleteEdges_adj, Set.mem_preimage, Sym2.latticeDualCrossedEdge_mk_add_single,
    mem_edgeSet, and_iff_right]
  exact latticeGraph_adj_iff_exists.2 ⟨i, .inl rfl⟩

theorem edgeSet_closedDualGraph (G : SimpleGraph (Fin 2 → ℤ)) :
    (closedDualGraph G).edgeSet =
      (latticeGraph 2).edgeSet \ Sym2.latticeDualCrossedEdge ⁻¹' G.edgeSet :=
  edgeSet_deleteEdges _

theorem closedDualGraph_le_latticeGraph (G : SimpleGraph (Fin 2 → ℤ)) :
    closedDualGraph G ≤ latticeGraph 2 :=
  deleteEdges_le _

/-- Closing more primal edges opens more dual edges. -/
theorem closedDualGraph_anti : Antitone closedDualGraph := fun _ _ h =>
  deleteEdges_anti (Set.preimage_mono (edgeSet_mono h))

/-- The closed dual graph reads only the lattice edges of the configuration. -/
@[simp]
theorem closedDualGraph_inf_latticeGraph (G : SimpleGraph (Fin 2 → ℤ)) :
    closedDualGraph (G ⊓ latticeGraph 2) = closedDualGraph G := by
  refine edgeSet_injective ?_
  ext e
  simp only [edgeSet_closedDualGraph, edgeSet_inf, Set.mem_sdiff, Set.mem_preimage,
    Set.mem_inter_iff, and_congr_right_iff, not_and]
  exact fun he =>
    ⟨fun h hG => h hG (Sym2.bijOn_latticeDualCrossedEdge.mapsTo he), fun h hG _ => h hG⟩

/-- When every primal edge is closed, the closed dual graph is the whole dual lattice. -/
@[simp]
theorem closedDualGraph_bot : closedDualGraph ⊥ = latticeGraph 2 := by
  simp [closedDualGraph]

/-- When every primal edge of the lattice is open, the closed dual graph has no edge. -/
@[simp]
theorem closedDualGraph_latticeGraph : closedDualGraph (latticeGraph 2) = ⊥ := by
  rw [closedDualGraph, deleteEdges_eq_bot]
  exact Sym2.bijOn_latticeDualCrossedEdge.mapsTo

end SimpleGraph

namespace TauCeti

/-- The ray edges: the dual edges from `(k, -1)` to `(k, 0)` for `k ≥ 0`. In the plane they cross
the primal edges from `(k, 0)` to `(k + 1, 0)`, which together cover the half-line
`{(t, 0) : t > 0}`. -/
def rayEdges : Set (Sym2 (Fin 2 → ℤ)) :=
  Set.range fun k : ℕ => s(![(k : ℤ), -1], ![(k : ℤ), 0])

theorem mem_rayEdges {e : Sym2 (Fin 2 → ℤ)} :
    e ∈ rayEdges ↔ ∃ k : ℕ, s(![(k : ℤ), -1], ![(k : ℤ), 0]) = e :=
  Iff.rfl

/-- The dual edge from `u` to `v` is a ray edge iff `u` and `v` lie in the same column `k ≥ 0`, in
the rows `-1` and `0`. -/
@[simp]
theorem mk_mem_rayEdges_iff {u v : Fin 2 → ℤ} :
    s(u, v) ∈ rayEdges ↔
      u 0 = v 0 ∧ 0 ≤ u 0 ∧ (u 1 = -1 ∧ v 1 = 0 ∨ u 1 = 0 ∧ v 1 = -1) := by
  rw [mem_rayEdges]
  constructor
  · rintro ⟨k, hk⟩
    rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨h0, hnn, h1⟩
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    refine ⟨k, Sym2.eq_iff.2 ?_⟩
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · refine .inl ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;>
        simp [← h0, hk, hu1, hv1]
    · refine .inr ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;>
        simp [← h0, hk, hu1, hv1]

instance : DecidablePred (· ∈ rayEdges) := fun e =>
  Sym2.recOnSubsingleton e fun _ _ => decidable_of_iff _ mk_mem_rayEdges_iff.symm

/-- The dual edge from `(k, -1)` to `(k, 0)`, a ray edge when `k ≥ 0`, crosses the primal edge
from `(k, 0)` to `(k + 1, 0)`. -/
theorem latticeDualCrossedEdge_mk_rayEdge (k : ℤ) :
    Sym2.latticeDualCrossedEdge s(![k, -1], ![k, 0]) = s(![k, 0], ![k + 1, 0]) := by
  rw [Sym2.latticeDualCrossedEdge_mk]
  congr 1 <;> ext i <;> fin_cases i <;> simp [add_comm]

/-- The ray edges are edges of the dual lattice. -/
theorem rayEdges_subset_edgeSet : rayEdges ⊆ (latticeGraph 2).edgeSet := by
  rintro _ ⟨k, rfl⟩
  refine mem_edgeSet_latticeGraph_iff.2 ⟨_, 1, Sym2.eq_iff.2 (.inl ⟨rfl, ?_⟩)⟩
  ext i
  fin_cases i <;> simp

end TauCeti

namespace SimpleGraph.Walk

variable {G H : SimpleGraph (Fin 2 → ℤ)} {u : Fin 2 → ℤ}

/-- A closed walk in a graph on `ℤ²` surrounds the origin when it uses an odd number of the ray
edges `TauCeti.rayEdges`, counted with multiplicity. For a cycle of the dual lattice, a simple
closed polygon of the plane, this says that the half-line `{(t, 0) : t > 0}` from the origin
meets the polygon an odd number of times. -/
def Surrounds (c : G.Walk u u) : Prop :=
  Odd (c.edges.countP (· ∈ rayEdges))

theorem surrounds_iff (c : G.Walk u u) : c.Surrounds ↔ Odd (c.edges.countP (· ∈ rayEdges)) :=
  Iff.rfl

@[simp]
theorem surrounds_reverse {c : G.Walk u u} : c.reverse.Surrounds ↔ c.Surrounds := by
  simp [surrounds_iff, edges_reverse, List.countP_reverse]

@[simp]
theorem surrounds_rotate {c : G.Walk u u} {v : Fin 2 → ℤ} (h : v ∈ c.support) :
    (c.rotate v h).Surrounds ↔ c.Surrounds := by
  rw [surrounds_iff, surrounds_iff, (c.rotate_edges v h).perm.countP_eq]

@[simp]
theorem surrounds_transfer {c : G.Walk u u} (hc : ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    (c.transfer H hc).Surrounds ↔ c.Surrounds := by
  rw [surrounds_iff, surrounds_iff, edges_transfer]

@[simp]
theorem surrounds_mapLe {c : G.Walk u u} (h : G ≤ H) : (c.mapLe h).Surrounds ↔ c.Surrounds := by
  rw [surrounds_iff, surrounds_iff, edges_mapLe_eq_edges]

@[simp]
theorem surrounds_copy {c : G.Walk u u} {v : Fin 2 → ℤ} (h : u = v) :
    (c.copy h h).Surrounds ↔ c.Surrounds := by
  subst h
  rfl

end SimpleGraph.Walk

namespace TauCeti

variable {G : SimpleGraph (Fin 2 → ℤ)} {x : Fin 2 → ℤ}

/-- The boundary of the unit square of the plane centred at `x`, as a closed walk of the dual
lattice. It runs through the dual points `x - (1, 1)`, `x - e₁`, `x` and `x - e₀`, that is,
through the corners `x - (1/2, 1/2)`, `x + (1/2, -1/2)`, `x + (1/2, 1/2)` and `x + (-1/2, 1/2)` of
the square. -/
def dualSquare (x : Fin 2 → ℤ) : (latticeGraph 2).Walk (x - 1) (x - 1) :=
  .cons (v := x - Pi.single 1 1)
    (latticeGraph_adj_iff_exists.2 ⟨0, .inl (by rw [one_eq_single_add_single]; abel)⟩) <|
  .cons (v := x) (latticeGraph_adj_iff_exists.2 ⟨1, .inl (by abel)⟩) <|
  .cons (v := x - Pi.single 0 1) (latticeGraph_adj_iff_exists.2 ⟨0, .inr rfl⟩) <|
  .cons (latticeGraph_adj_iff_exists.2 ⟨1, .inr (by rw [one_eq_single_add_single]; abel)⟩) .nil

theorem support_dualSquare (x : Fin 2 → ℤ) :
    (dualSquare x).support =
      [x - 1, x - Pi.single 1 1, x, x - Pi.single 0 1, x - 1] :=
  (rfl)

theorem edges_dualSquare (x : Fin 2 → ℤ) :
    (dualSquare x).edges =
      [s(x - 1, x - Pi.single 1 1), s(x - Pi.single 1 1, x), s(x, x - Pi.single 0 1),
        s(x - Pi.single 0 1, x - 1)] :=
  (rfl)

/-- The square around a point is a cycle of the dual lattice. -/
theorem isCycle_dualSquare (x : Fin 2 → ℤ) : (dualSquare x).IsCycle := by
  simp only [dualSquare, Walk.cons_isCycle_iff, Walk.isPath_def, Walk.support_cons,
    Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
  simp [funext_iff, Fin.forall_fin_two]
  omega

/-- The square around `x` surrounds the origin exactly when `x` is the origin. -/
theorem surrounds_dualSquare_iff : (dualSquare x).Surrounds ↔ x = 0 := by
  rw [Walk.surrounds_iff, edges_dualSquare, funext_iff, Fin.forall_fin_two]
  by_cases h1 : x 1 = 0
  · rcases lt_trichotomy (x 0) 0 with h0 | h0 | h0
    · simp [h1, h0.ne, h0.not_ge, show ¬1 ≤ x 0 by omega]
    · simp [h1, h0]
    · simp [h1, h0.ne', h0.le, show 1 ≤ x 0 by omega]
  · simp [h1, show ¬(x 1 = -1 ∧ x 1 - 1 = 0) by omega,
      show ¬(x 1 - 1 = 0 ∧ x 1 = -1) by omega]

/-- The edges of the square around `x` cross the four edges of `ℤ²` at `x`. -/
private theorem map_latticeDualCrossedEdge_edges_dualSquare (x : Fin 2 → ℤ) :
    (dualSquare x).edges.map Sym2.latticeDualCrossedEdge =
      [s(x - Pi.single 1 1, x), s(x, x + Pi.single 0 1), s(x, x + Pi.single 1 1),
        s(x - Pi.single 0 1, x)] := by
  simp only [edges_dualSquare, List.map_cons, List.map_nil, Sym2.latticeDualCrossedEdge_mk,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ext i <;> fin_cases i <;> simp

/-- The square around `x` lies in the closed dual graph of `G` exactly when no edge of `G` joins
`x` to a lattice neighbour, that is, when the open cluster of `x` among the lattice edges of `G`
is `{x}`. -/
theorem forall_mem_edges_dualSquare_mem_edgeSet_closedDualGraph_iff :
    (∀ e ∈ (dualSquare x).edges, e ∈ (closedDualGraph G).edgeSet) ↔
      ∀ y, (latticeGraph 2).Adj x y → ¬G.Adj x y := by
  have h : (∀ e ∈ (dualSquare x).edges, e ∈ (closedDualGraph G).edgeSet) ↔
      ∀ e ∈ (dualSquare x).edges.map Sym2.latticeDualCrossedEdge, e ∉ G.edgeSet := by
    simp only [List.forall_mem_map, edgeSet_closedDualGraph, Set.mem_sdiff, Set.mem_preimage]
    exact forall₂_congr fun e he => and_iff_right ((dualSquare x).edges_subset_edgeSet he)
  rw [h, map_latticeDualCrossedEdge_edges_dualSquare]
  simp only [List.forall_mem_cons, mem_edgeSet, latticeGraph_adj_iff_exists,
    Fin.exists_fin_two, or_imp, forall_and, forall_eq]
  rw [G.adj_comm (x - Pi.single 1 1), G.adj_comm (x - Pi.single 0 1)]
  tauto

/-- If no edge of `G` joins the origin to a lattice neighbour, then some cycle of the closed dual
graph of `G` surrounds the origin: the square around the origin. -/
theorem exists_isCycle_surrounds_of_forall_not_adj
    (h : ∀ y, (latticeGraph 2).Adj 0 y → ¬G.Adj 0 y) :
    ∃ (u : Fin 2 → ℤ) (c : (closedDualGraph G).Walk u u), c.IsCycle ∧ c.Surrounds := by
  have hc := forall_mem_edges_dualSquare_mem_edgeSet_closedDualGraph_iff.2 h
  exact ⟨_, (dualSquare 0).transfer _ hc, (isCycle_dualSquare 0).transfer hc,
    (Walk.surrounds_transfer hc).2 (surrounds_dualSquare_iff.2 rfl)⟩

end TauCeti
