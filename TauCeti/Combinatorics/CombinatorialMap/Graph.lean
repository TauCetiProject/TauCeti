/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.CombinatorialMap.Basic

/-!
# The graph of a combinatorial map and its balls

The *graph* of a combinatorial map `M` is the simple graph `TauCeti.CombinatorialMap.graph` on its
vertices in which two distinct vertices are adjacent when an edge of `M` joins them: loops and
multiple edges are forgotten. Graph distances in a map are the extended distances
`SimpleGraph.edist` of this graph. For a map rooted at a dart `ρ`, `M.rootDist ρ d` is the extended
distance from the vertex of `ρ` to the vertex of `d`. It is `⊤` when no path joins the two vertices.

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
* `TauCeti.CombinatorialMap.rootDist`: the extended graph distance between the vertices of two
  darts.
* `TauCeti.CombinatorialMap.ballDarts`: the darts of the edges meeting the ball of radius `r`
  around the vertex of a dart.

## Main statements

* `TauCeti.CombinatorialMap.graph_adj_iff`: two distinct vertices are adjacent exactly when an
  edge of the multigraph joins them.
* `TauCeti.CombinatorialMap.reachable_vertexOf_α`: the two ends of an edge lie in one component.
* `TauCeti.CombinatorialMap.exists_walk_iterate_facePerm`: the way along a face is a walk in the
  graph.
* `TauCeti.CombinatorialMap.ncard_edgeSet_graph_le_edgeCount`: the graph has at most as many edges
  as the map.
* `TauCeti.CombinatorialMap.rootDist_α_right_le`: crossing an edge increases the distance from the
  root by at most `1`.
* `TauCeti.CombinatorialMap.α_mem_ballDarts_iff`, `TauCeti.CombinatorialMap.ballDarts_mono`,
  `TauCeti.CombinatorialMap.ballDarts_zero`, `TauCeti.CombinatorialMap.mem_ballDarts_self`,
  `TauCeti.CombinatorialMap.ballDarts_eq_empty_iff`, `TauCeti.CombinatorialMap.iUnion_ballDarts`.
* `TauCeti.CombinatorialMap.ballDarts_eq_univ_of_eccent_lt`: the ball darts of a radius larger than
  the largest distance from the root are all the darts.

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

/-- The way along a face from the dart `d` to `φⁿ d` is a walk in the graph: some walk between their
vertices visits only vertices of the darts `d, φ d, …, φⁿ d`. -/
theorem exists_walk_iterate_facePerm (d : D) (n : ℕ) :
    ∃ p : M.graph.Walk (M.vertexOf d) (M.vertexOf (M.facePerm^[n] d)),
      ∀ v ∈ p.support, ∃ i ≤ n, M.vertexOf (M.facePerm^[i] d) = v := by
  induction n with
  | zero => exact ⟨.nil, fun v hv ↦ ⟨0, le_rfl, by simpa [eq_comm] using hv⟩⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    have hv : M.vertexOf (M.facePerm^[n + 1] d) = M.vertexOf (M.α (M.facePerm^[n] d)) := by
      rw [iterate_succ_apply', facePerm_apply, vertexOf_σ]
    obtain h | h := M.graph_adj_or_eq (M.facePerm^[n] d)
    · refine ⟨(p.concat h).copy rfl hv.symm, fun v hv' ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat, List.mem_append,
        List.mem_singleton] at hv'
      obtain h' | rfl := hv'
      · obtain ⟨i, hi, rfl⟩ := hp v h'
        exact ⟨i, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, hv⟩
    · refine ⟨p.copy rfl (h.trans hv.symm), fun v hv' ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := hp v (by simpa using hv')
      exact ⟨i, by omega, rfl⟩

/-- The graph of a map with finitely many edges has at most as many edges as the map. -/
theorem ncard_edgeSet_graph_le_edgeCount [Finite M.Edge] :
    M.graph.edgeSet.ncard ≤ M.edgeCount := by
  -- Every edge of the graph is the pair of ends of an edge of the map.
  have hsub : M.graph.edgeSet ⊆
      range fun e : M.Edge ↦ s(M.vertexOf e.out, M.vertexOf (M.α e.out)) := by
    intro s hs
    induction s with
    | mk x y =>
      obtain ⟨-, d, rfl, rfl⟩ := M.graph_adj_iff_exists_dart.1 hs
      refine ⟨M.edgeOf d, ?_⟩
      obtain h | h := M.edgeOf_eq_edgeOf_iff.1 (M.edgeOf_out (M.edgeOf d)).symm <;>
        simp [h, Sym2.eq_swap]
  rw [← natCard_edge]
  exact (ncard_le_ncard hsub (finite_range _)).trans
    ((Nat.card_coe_set_eq _).symm.trans_le (Finite.card_range_le _))

/-! ### Distances from a root dart -/

/-- The extended graph distance from the vertex of `ρ` to the vertex of `d`. It is `⊤` when no path
joins the two vertices. -/
noncomputable def rootDist (ρ d : D) : ℕ∞ := M.graph.edist (M.vertexOf ρ) (M.vertexOf d)

/-- The distance from the root is the extended distance of the graph between the two vertices. -/
theorem rootDist_def (ρ d : D) :
    M.rootDist ρ d = M.graph.edist (M.vertexOf ρ) (M.vertexOf d) := (rfl)

/-- The distance from the root `ρ` to `d` is `0` iff the two darts start at the same vertex. -/
@[simp]
theorem rootDist_eq_zero_iff {ρ d : D} : M.rootDist ρ d = 0 ↔ M.vertexOf ρ = M.vertexOf d :=
  SimpleGraph.edist_eq_zero_iff

/-- The root is at distance `0` from itself. -/
@[simp]
theorem rootDist_self (ρ : D) : M.rootDist ρ ρ = 0 := by simp

/-- The distance between the vertices of two darts is symmetric. -/
theorem rootDist_comm (ρ d : D) : M.rootDist ρ d = M.rootDist d ρ := SimpleGraph.edist_comm

/-- The distance between the vertices of two darts satisfies the triangle inequality. -/
theorem rootDist_triangle (d₁ d₂ d₃ : D) :
    M.rootDist d₁ d₃ ≤ M.rootDist d₁ d₂ + M.rootDist d₂ d₃ :=
  SimpleGraph.edist_triangle

/-- The distance from the root depends only on the vertices of the two darts. -/
theorem rootDist_congr {ρ ρ' d d' : D} (hρ : M.vertexOf ρ = M.vertexOf ρ')
    (hd : M.vertexOf d = M.vertexOf d') : M.rootDist ρ d = M.rootDist ρ' d' := by
  rw [rootDist_def, hρ, hd, rootDist_def]

/-- Rotating the root around its vertex does not change the distances. -/
@[simp]
theorem rootDist_σ_left (ρ d : D) : M.rootDist (M.σ ρ) d = M.rootDist ρ d :=
  M.rootDist_congr (M.vertexOf_σ ρ) rfl

/-- The darts at a vertex are at the same distance from the root. -/
@[simp]
theorem rootDist_σ_right (ρ d : D) : M.rootDist ρ (M.σ d) = M.rootDist ρ d :=
  M.rootDist_congr rfl (M.vertexOf_σ d)

/-- The two ends of an edge are at distance at most `1`. The distance is `0` for a loop. -/
theorem rootDist_α_le_one (d : D) : M.rootDist d (M.α d) ≤ 1 :=
  SimpleGraph.edist_le_one_iff_adj_or_eq.2 (M.graph_adj_or_eq d)

/-- Crossing an edge increases the distance from the root by at most `1`. -/
theorem rootDist_α_right_le (ρ d : D) : M.rootDist ρ (M.α d) ≤ M.rootDist ρ d + 1 :=
  (M.rootDist_triangle ρ d _).trans (by gcongr; exact M.rootDist_α_le_one d)

/-- A dart is at finite distance from the root iff a path joins its vertex to the root vertex. -/
theorem rootDist_ne_top_iff {ρ d : D} :
    M.rootDist ρ d ≠ ⊤ ↔ M.graph.Reachable (M.vertexOf ρ) (M.vertexOf d) :=
  SimpleGraph.edist_ne_top_iff_reachable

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

/-- A dart lies in the ball darts of radius `r` around `ρ` exactly when it or its opposite dart is
at distance `< r` from `ρ`. -/
theorem mem_ballDarts_iff_rootDist_lt {ρ d : D} {r : ℕ} :
    d ∈ M.ballDarts ρ r ↔ M.rootDist ρ d < r ∨ M.rootDist ρ (M.α d) < r := by
  rw [M.rootDist_comm ρ, M.rootDist_comm ρ, mem_ballDarts, rootDist_def, rootDist_def]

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

/-- The union of the ball darts of all radii is the set of darts at finite distance from `ρ`. -/
theorem iUnion_ballDarts_eq_setOf_rootDist_ne_top (ρ : D) :
    ⋃ r : ℕ, M.ballDarts ρ r = {d | M.rootDist ρ d ≠ ⊤} := by
  simp only [iUnion_ballDarts, rootDist_ne_top_iff, SimpleGraph.reachable_comm]

/-- If the largest distance from the vertex of `ρ`, its eccentricity, is less than `r`, then every
dart lies in the ball darts of radius `r`. The eccentricity is `⊤` when the graph is not connected
or the distances are unbounded, and then no `r` satisfies the hypothesis. -/
theorem ballDarts_eq_univ_of_eccent_lt {ρ : D} {r : ℕ}
    (h : M.graph.eccent (M.vertexOf ρ) < r) : M.ballDarts ρ r = univ :=
  eq_univ_of_forall fun d ↦ by
    simp only [mem_ballDarts]
    left
    rw [SimpleGraph.edist_comm]
    exact lt_of_le_of_lt SimpleGraph.edist_le_eccent h

end CombinatorialMap

end TauCeti
