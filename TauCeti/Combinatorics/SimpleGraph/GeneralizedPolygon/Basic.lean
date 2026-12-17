/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Generalized polygons

A generalized `m`-gon is an incidence geometry of points and lines whose incidence graph is
connected, bipartite, of diameter `m` and girth `2m`. We work directly with the incidence graph:
a simple graph `G` together with a colouring `c : G.Coloring Bool`, whose colour classes are the
points (`false`) and the lines (`true`). The point graph and the line graph are the two halves of
the distance-`2` graph of `G`.

## Main definitions

* `SimpleGraph.IsGeneralizedPolygon G m`: `G` is a generalized `m`-gon, as a bipartite graph:
  connected, `2`-colourable, of diameter `m` and extended girth `2m`, with `m ≥ 2`.
* `SimpleGraph.HasOrder G c s t`: the colouring `c` has order `(s, t)`, that is, every line has
  degree `s + 1` and every point has degree `t + 1`.
* `SimpleGraph.pointGraph G c b`: the graph on the vertices of colour `b` in which two vertices
  are adjacent when they lie at distance `2` in `G`.

## Main results

* `SimpleGraph.Coloring.even_dist_iff`: in a graph with a colouring by `Bool`, the distance
  between two reachable vertices is even exactly when they have the same colour.
* `SimpleGraph.IsGeneralizedPolygon.dist_le`: the distances in a generalized `m`-gon are at most
  `m`.

## References

* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989, §6.5.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §5.6 and §10.8.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A **generalized `m`-gon**, as a bipartite graph: connected, `2`-colourable, of diameter `m`
and extended girth `2m`, with `m ≥ 2`. -/
structure IsGeneralizedPolygon (m : ℕ) : Prop where
  two_le : 2 ≤ m
  connected : G.Connected
  colorable : G.Colorable 2
  diam_eq : G.diam = m
  egirth_eq : G.egirth = (2 * m : ℕ)

/-- A colouring has **order `(s, t)`** when lines (colour `true`) have degree `s + 1` and points
(colour `false`) have degree `t + 1`. -/
def HasOrder [G.LocallyFinite] (c : G.Coloring Bool) (s t : ℕ) : Prop :=
  ∀ v, G.degree v = if c v then s + 1 else t + 1

/-- The **point graph** (`b = false`) or **line graph** (`b = true`): the vertices of one colour,
adjacent when at distance `2`. -/
def pointGraph (c : G.Coloring Bool) (b : Bool) : SimpleGraph {v // c v = b} :=
  SimpleGraph.fromRel fun x y ↦ G.dist x y = 2

variable {G}

/-- Two vertices of the point graph are adjacent exactly when they are at distance `2` in `G`. -/
@[simp]
theorem pointGraph_adj {c : G.Coloring Bool} {b : Bool} {x y : {v // c v = b}} :
    (G.pointGraph c b).Adj x y ↔ G.dist x y = 2 := by
  rw [pointGraph, fromRel_adj, dist_comm (u := (y : V)), or_self]
  refine ⟨And.right, fun h ↦ ⟨fun hxy ↦ ?_, h⟩⟩
  simp [hxy] at h

/-- Adjacency in a point graph is decidable. -/
noncomputable instance instDecidableRelPointGraph (c : G.Coloring Bool) (b : Bool) :
    DecidableRel (G.pointGraph c b).Adj :=
  fun _ _ ↦ decidable_of_iff _ pointGraph_adj.symm

/-- In a graph coloured by `Bool`, the distance between two reachable vertices is even exactly
when they have the same colour. -/
theorem Coloring.even_dist_iff (c : G.Coloring Bool) {u v : V} (h : G.Reachable u v) :
    Even (G.dist u v) ↔ (c u ↔ c v) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  rw [← hp, c.even_length_iff_congr]

section HasOrder

variable [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ}

/-- The defining property of a colouring of order `(s, t)`. -/
theorem hasOrder_iff :
    G.HasOrder c s t ↔ ∀ v, G.degree v = if c v then s + 1 else t + 1 := Iff.rfl

/-- In a colouring of order `(s, t)`, every line has degree `s + 1`. -/
theorem HasOrder.degree_of_true (h : G.HasOrder c s t) {v : V} (hv : c v = true) :
    G.degree v = s + 1 := by
  simpa [hv] using h v

/-- In a colouring of order `(s, t)`, every point has degree `t + 1`. -/
theorem HasOrder.degree_of_false (h : G.HasOrder c s t) {v : V} (hv : c v = false) :
    G.degree v = t + 1 := by
  simpa [hv] using h v

end HasOrder

namespace IsGeneralizedPolygon

variable {m : ℕ}

/-- A generalized polygon has finite extended diameter. -/
theorem ediam_ne_top (hP : G.IsGeneralizedPolygon m) : G.ediam ≠ ⊤ :=
  ediam_ne_top_of_diam_ne_zero (by rw [hP.diam_eq]; have := hP.two_le; omega)

/-- The distance between two vertices of a generalized `m`-gon is at most `m`. -/
theorem dist_le (hP : G.IsGeneralizedPolygon m) (u v : V) : G.dist u v ≤ m :=
  hP.diam_eq ▸ dist_le_diam hP.ediam_ne_top

end IsGeneralizedPolygon

end SimpleGraph
