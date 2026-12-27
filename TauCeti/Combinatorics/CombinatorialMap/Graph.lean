/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.CombinatorialMap.Basic

/-!
# The graph of a combinatorial map and its balls

The *graph* of a combinatorial map `M` is the simple graph `TauCeti.CombinatorialMap.graph` on its
vertices in which two distinct vertices are adjacent when an edge of `M` joins them: loops and
multiple edges are forgotten. Graph distances in a map are the extended distances
`SimpleGraph.edist` of this graph.

The *ball darts* `M.ballDarts ρ r` of radius `r : ℕ` around a root dart `ρ` are both darts of every
edge with an endpoint at distance `< r` from the vertex of `ρ`, that is, the darts of the edges
meeting the graph ball `M.graph.ball (M.vertexOf ρ) r`. This set is closed under the edge
involution, increases with `r`, is empty for `r = 0`, contains `ρ` for `r ≥ 1`, and its union over
`r` is the set of darts whose vertex is reachable from the vertex of `ρ`. It carries the ball of
radius `r` of the rooted map in the local topology of rooted maps: the ball keeps these darts with
the rotation induced by first returns. An edge joining two vertices at distance exactly `r` is not
kept.

## Main definitions

* `TauCeti.CombinatorialMap.graph`: the simple graph of a map on its vertices.
* `TauCeti.CombinatorialMap.ballDarts`: the darts of the edges meeting the ball of radius `r`
  around the vertex of a dart.

## Main statements

* `TauCeti.CombinatorialMap.graph_adj_iff`: two distinct vertices are adjacent exactly when an
  edge of the multigraph joins them.
* `TauCeti.CombinatorialMap.reachable_vertexOf_α`: the two ends of an edge lie in one component.
* `TauCeti.CombinatorialMap.α_mem_ballDarts_iff`, `TauCeti.CombinatorialMap.ballDarts_mono`,
  `TauCeti.CombinatorialMap.ballDarts_zero`, `TauCeti.CombinatorialMap.mem_ballDarts_self`,
  `TauCeti.CombinatorialMap.ballDarts_eq_empty_iff`, `TauCeti.CombinatorialMap.mem_ballDarts_one`,
  `TauCeti.CombinatorialMap.iUnion_ballDarts`.

## References

* N. Curien, *Peeling random planar maps*, École d'Été de Probabilités de Saint-Flour XLIX (2019),
  Lecture Notes in Math. 2335, Springer, 2023, §2.1.2, pp. 31–32 (the ball `[m]_r`).
-/

open Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### The graph of a map -/

/-- The simple graph of a map on its vertices: two distinct vertices are adjacent when an edge
joins them. Loops and the multiplicities of multiple edges are forgotten. -/
def graph : SimpleGraph M.Vertex :=
  SimpleGraph.fromRel fun x y ↦ ∃ d, M.vertexOf d = x ∧ M.vertexOf (M.α d) = y

/-- Two vertices are adjacent in the graph of a map exactly when they are distinct and some dart
starts at the first with its opposite dart at the second. -/
@[simp]
theorem graph_adj_iff_exists_dart {x y : M.Vertex} :
    M.graph.Adj x y ↔ x ≠ y ∧ ∃ d, M.vertexOf d = x ∧ M.vertexOf (M.α d) = y := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (h | ⟨d, rfl, rfl⟩)
  · exact h
  · exact ⟨M.α d, rfl, by rw [α_α]⟩

/-- Two distinct vertices are adjacent in the graph of a map exactly when an edge of the
multigraph joins them. -/
theorem graph_adj_iff {x y : M.Vertex} : M.graph.Adj x y ↔ x ≠ y ∧ M.multigraph.Adj x y := by
  rw [graph_adj_iff_exists_dart]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨_, M.isLink_edgeOf d⟩
  · rintro ⟨_, he⟩
    obtain ⟨d, -, hd, hd'⟩ := M.multigraph_isLink_iff.1 he
    exact ⟨d, hd, hd'⟩

/-- The vertex of a dart and the vertex of its opposite dart are equal or adjacent. -/
theorem graph_adj_or_eq (d : D) :
    M.graph.Adj (M.vertexOf d) (M.vertexOf (M.α d)) ∨ M.vertexOf d = M.vertexOf (M.α d) := by
  by_cases h : M.vertexOf d = M.vertexOf (M.α d)
  · exact Or.inr h
  · exact Or.inl (M.graph_adj_iff_exists_dart.2 ⟨h, d, rfl, rfl⟩)

/-- The two ends of an edge lie in one connected component of the graph. -/
theorem reachable_vertexOf_α (d : D) : M.graph.Reachable (M.vertexOf d) (M.vertexOf (M.α d)) :=
  (M.graph_adj_or_eq d).elim SimpleGraph.Adj.reachable fun h ↦ h ▸ SimpleGraph.Reachable.refl _

/-- Every neighbour of a vertex is the vertex of the opposite dart of one of its darts. -/
theorem neighborSet_graph_subset (v : M.Vertex) :
    M.graph.neighborSet v ⊆ (fun d ↦ M.vertexOf (M.α d)) '' (M.vertexOf ⁻¹' {v}) := by
  intro w hw
  obtain ⟨-, d, rfl, rfl⟩ := M.graph_adj_iff_exists_dart.1 hw
  exact ⟨d, rfl, rfl⟩

/-! ### Ball darts -/

/-- The darts of the ball of radius `r` around the vertex of `ρ`: both darts of every edge with an
endpoint at graph distance `< r` from the vertex of `ρ`. -/
def ballDarts (ρ : D) (r : ℕ) : Set D :=
  {d | M.vertexOf d ∈ M.graph.ball (M.vertexOf ρ) r ∨
    M.vertexOf (M.α d) ∈ M.graph.ball (M.vertexOf ρ) r}

variable {M}

/-- A dart lies in the ball darts of radius `r` exactly when it or its opposite dart starts at
distance `< r` from the vertex of `ρ`. -/
@[simp]
theorem mem_ballDarts {ρ d : D} {r : ℕ} :
    d ∈ M.ballDarts ρ r ↔ M.graph.edist (M.vertexOf d) (M.vertexOf ρ) < r ∨
      M.graph.edist (M.vertexOf (M.α d)) (M.vertexOf ρ) < r :=
  Iff.rfl

/-- The ball darts are closed under the edge involution. -/
theorem α_mem_ballDarts_iff {ρ d : D} {r : ℕ} : M.α d ∈ M.ballDarts ρ r ↔ d ∈ M.ballDarts ρ r := by
  simp only [mem_ballDarts, α_α, or_comm]

/-- The ball darts are mapped into themselves by the edge involution. -/
theorem mapsTo_α_ballDarts (ρ : D) (r : ℕ) : MapsTo M.α (M.ballDarts ρ r) (M.ballDarts ρ r) :=
  fun _ ↦ α_mem_ballDarts_iff.2

/-- The ball darts increase with the radius. -/
theorem ballDarts_mono (ρ : D) : Monotone (M.ballDarts ρ) := by
  intro r s h d hd
  have hrs : ((r : ℕ∞)) ≤ s := by exact_mod_cast h
  exact hd.imp (fun hv ↦ SimpleGraph.ball_mono hrs hv) (fun hv ↦ SimpleGraph.ball_mono hrs hv)

/-- No dart lies in the ball of radius `0`. -/
@[simp]
theorem ballDarts_zero (ρ : D) : M.ballDarts ρ 0 = ∅ := by
  simp [ballDarts]

/-- The root lies in every ball of positive radius. -/
theorem mem_ballDarts_self {ρ : D} {r : ℕ} (hr : 0 < r) : ρ ∈ M.ballDarts ρ r :=
  Or.inl (SimpleGraph.mem_ball_self (by exact_mod_cast hr))

/-- The ball darts are empty exactly for the radius `0`. -/
@[simp]
theorem ballDarts_eq_empty_iff {ρ : D} {r : ℕ} : M.ballDarts ρ r = ∅ ↔ r = 0 := by
  refine ⟨fun h ↦ Nat.eq_zero_of_not_pos fun hr ↦ ?_, fun h ↦ h ▸ ballDarts_zero ρ⟩
  exact notMem_empty ρ (h ▸ mem_ballDarts_self hr)

/-- The ball darts of radius `1` are the darts of the edges at the vertex of the root. -/
theorem mem_ballDarts_one {ρ d : D} : d ∈ M.ballDarts ρ 1 ↔
    M.vertexOf d = M.vertexOf ρ ∨ M.vertexOf (M.α d) = M.vertexOf ρ := by
  simp

/-- The union of the ball darts of all radii is the set of darts whose vertex is reachable from
the vertex of `ρ`. -/
theorem iUnion_ballDarts (ρ : D) :
    ⋃ r : ℕ, M.ballDarts ρ r = {d | M.graph.Reachable (M.vertexOf d) (M.vertexOf ρ)} := by
  ext d
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨r, h | h⟩
    · exact SimpleGraph.reachable_of_edist_ne_top (SimpleGraph.mem_ball.1 h).ne_top
    · exact (M.reachable_vertexOf_α d).trans
        (SimpleGraph.reachable_of_edist_ne_top (SimpleGraph.mem_ball.1 h).ne_top)
  · intro h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (SimpleGraph.edist_ne_top_iff_reachable.2 h)
    refine ⟨k + 1, Or.inl ?_⟩
    rw [SimpleGraph.mem_ball, ← hk]
    exact_mod_cast k.lt_succ_self

end CombinatorialMap

end TauCeti
