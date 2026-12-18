/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import TauCeti.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Distance graphs and antipodal graphs

The *distance-`i` graph* `G.distanceGraph i` of a graph `G` joins two distinct vertices when they
are at distance `i` in `G`. A graph is *antipodal* when two distinct vertices at distance `diam`
from a common vertex are at distance `diam` from each other.

## Main definitions

* `SimpleGraph.distanceGraph`: the distance-`i` graph of a graph.
* `SimpleGraph.IsAntipodal`: a graph is antipodal.

## Main results

* `SimpleGraph.Colorable.not_connected_distanceGraph_two`: a `2`-colourable graph with an edge has
  a disconnected distance-`2` graph.
* `SimpleGraph.IsAntipodal.not_connected_distanceGraph_diam`: an antipodal graph of diameter at
  least `2` has a disconnected distance-`diam` graph.

## Implementation notes

Antipodal distance-regular graphs were formalized before in PaperLib
(`Combinatorics/DistanceRegular/TaylorGraph.lean`, google-deepmind/formal-papers).
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **distance-`i` graph** of `G`, joining two distinct vertices at distance `i` in `G`. -/
def distanceGraph (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y ↦ G.dist x y = i

/-- Adjacency in a distance graph is decidable. -/
noncomputable instance instDecidableRelDistanceGraph [DecidableEq V] (i : ℕ) :
    DecidableRel (G.distanceGraph i).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (G.dist x y = i ∨ G.dist y x = i)))

/-- A graph is **antipodal** when two distinct vertices at distance `diam` from a common vertex
are at distance `diam` from each other. -/
def IsAntipodal : Prop :=
  ∀ x y z, G.dist x y = G.diam → G.dist x z = G.diam → y ≠ z → G.dist y z = G.diam

variable {G}

/-- Two vertices are adjacent in the distance-`i` graph when they are distinct and at distance
`i`. -/
@[simp]
theorem distanceGraph_adj {i : ℕ} {x y : V} :
    (G.distanceGraph i).Adj x y ↔ x ≠ y ∧ G.dist x y = i := by
  rw [distanceGraph, fromRel_adj, dist_comm (u := y), or_self]

/-- Two vertices at distance `i` are joined by a walk in the distance-`i` graph. -/
theorem reachable_distanceGraph_of_dist_eq {i : ℕ} {x y : V} (h : G.dist x y = i) :
    (G.distanceGraph i).Reachable x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Reachable.refl _
  · exact (distanceGraph_adj.2 ⟨hxy, h⟩).reachable

/-- The distance-`1` graph of `G` is `G`. -/
@[simp]
theorem distanceGraph_one : G.distanceGraph 1 = G := by
  ext x y
  rw [distanceGraph_adj, dist_eq_one_iff_adj]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

/-- The distance-`0` graph of a preconnected graph has no edges. -/
theorem Preconnected.distanceGraph_zero (hG : G.Preconnected) : G.distanceGraph 0 = ⊥ := by
  ext x y
  simp [(hG x y).dist_eq_zero_iff]

/-- Unfolds `SimpleGraph.IsAntipodal`. -/
theorem isAntipodal_def : G.IsAntipodal ↔
    ∀ x y z, G.dist x y = G.diam → G.dist x z = G.diam → y ≠ z → G.dist y z = G.diam :=
  (Iff.rfl)

/-- In a `2`-colourable graph, two adjacent vertices are not joined by a walk in the
distance-`2` graph: vertices at distance `2` have the same colour. -/
theorem Colorable.not_reachable_distanceGraph_two (h : G.Colorable 2) {x y : V}
    (hxy : G.Adj x y) : ¬(G.distanceGraph 2).Reachable x y := by
  obtain ⟨c⟩ := h
  refine fun hr ↦ c.valid hxy (Relation.reflTransGen_le_of_equivalence_of_le
    (r := fun u v ↦ c u = c v) ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩ (fun u v huv ↦ ?_) x y
    ((reachable_iff_reflTransGen x y).1 hr))
  let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  obtain ⟨p, hp⟩ :=
    exists_walk_of_dist_ne_zero (u := u) (v := v) (by rw [(distanceGraph_adj.1 huv).2]; decide)
  exact (Equiv.injective finTwoEquiv).eq_iff.1
    (Bool.eq_iff_iff.2 ((c'.even_length_iff_congr p).1
      (by rw [hp, (distanceGraph_adj.1 huv).2]; decide)))

/-- A `2`-colourable graph with an edge has a disconnected distance-`2` graph. -/
theorem Colorable.not_connected_distanceGraph_two (h : G.Colorable 2) (hG : G ≠ ⊥) :
    ¬(G.distanceGraph 2).Connected := fun hc ↦ by
  obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.1 hG
  exact h.not_reachable_distanceGraph_two hxy (hc.preconnected x y)

/-- In an antipodal graph, two vertices are joined by a walk in the distance-`diam` graph exactly
when they are equal or at distance `diam`: the components of the distance-`diam` graph are the
antipodal classes. -/
theorem IsAntipodal.reachable_distanceGraph_diam_iff (h : G.IsAntipodal) {x y : V} :
    (G.distanceGraph G.diam).Reachable x y ↔ x = y ∨ G.dist x y = G.diam := by
  refine ⟨fun hxy ↦ Relation.reflTransGen_le_of_equivalence_of_le
    (r := fun x y ↦ x = y ∨ G.dist x y = G.diam) ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    (fun u v huv ↦ Or.inr (distanceGraph_adj.1 huv).2) x y
    ((reachable_iff_reflTransGen x y).1 hxy), ?_⟩
  · rintro u v (rfl | huv)
    · exact Or.inl rfl
    · exact Or.inr (by rwa [dist_comm])
  · rintro u v w (rfl | huv) (rfl | hvw)
    · exact Or.inl rfl
    · exact Or.inr hvw
    · exact Or.inr huv
    · by_cases huw : u = w
      · exact Or.inl huw
      · exact Or.inr (h v u w (by rwa [dist_comm]) hvw huw)
  · rintro (rfl | hxy)
    · rfl
    · exact reachable_distanceGraph_of_dist_eq hxy

/-- An antipodal graph of diameter at least `2` has a disconnected distance-`diam` graph. -/
theorem IsAntipodal.not_connected_distanceGraph_diam (h : G.IsAntipodal) (hd : 2 ≤ G.diam) :
    ¬(G.distanceGraph G.diam).Connected := fun hc ↦ by
  have := hc.nonempty
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam (G := G) (i := 1) (by omega)
  rcases h.reachable_distanceGraph_diam_iff.1 (hc.preconnected x y) with rfl | h'
  · simp at hxy
  · omega

end SimpleGraph
