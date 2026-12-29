/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic

/-!
# Distance-transitive graphs

We define `SimpleGraph.IsDistanceTransitive` and show that it implies
`SimpleGraph.IsDistanceRegular` from `TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic`.
Pairs of vertices at distance `0` and `1` are the vertices and the darts, so a distance-transitive
graph is also vertex- and arc-transitive.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, 2001, §4.5.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- A graph `G` is distance-transitive if it is connected and any ordered pair of vertices
can be carried by a graph automorphism to any ordered pair at the same distance. -/
structure IsDistanceTransitive (G : SimpleGraph V) : Prop where
  /-- The graph `G` is connected. -/
  connected : G.Connected
  /-- Equal distances allow an automorphism `φ` that maps `x` to `x'` and `y` to `y'`. -/
  exists_iso_of_dist_eq {x y x' y' : V} (h : G.dist x y = G.dist x' y') :
    ∃ φ : G ≃g G, φ x = x' ∧ φ y = y'

/-- The structure fields characterize distance-transitivity. -/
theorem isDistanceTransitive_def {G : SimpleGraph V} :
    G.IsDistanceTransitive ↔ G.Connected ∧
      ∀ ⦃x y x' y' : V⦄, G.dist x y = G.dist x' y' →
        ∃ φ : G ≃g G, φ x = x' ∧ φ y = y' := by
  constructor
  · intro h
    exact ⟨h.connected, fun {_ _ _ _} hdist ↦ h.exists_iso_of_dist_eq hdist⟩
  · rintro ⟨hconn, htrans⟩
    exact ⟨hconn, fun hdist ↦ htrans hdist⟩

/-- A finite distance-transitive graph `G` is distance-regular: automorphisms preserve the
counts of neighbours lying one step closer to or farther from the first vertex. -/
theorem IsDistanceTransitive.isDistanceRegular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsDistanceTransitive) : G.IsDistanceRegular := by
  refine (isDistanceRegular_def G).mpr ⟨hG.connected, ?_⟩
  intro x y x' y' hxy
  obtain ⟨φ, hx, hy⟩ := hG.exists_iso_of_dist_eq hxy
  have card_eq (p : ℕ → Prop) [DecidablePred p] :
      #{z | G.Adj y z ∧ p (G.dist x z)} = #{z | G.Adj y' z ∧ p (G.dist x' z)} := by
    simpa only [hx, hy] using φ.card_filter_adj_dist_eq x y p
  rw [← hxy]
  exact ⟨card_eq (fun d ↦ d + 1 = G.dist x y), card_eq (fun d ↦ d = G.dist x y + 1)⟩

/-- A distance-transitive graph is vertex-transitive: every vertex is at distance `0` from
itself. -/
theorem IsDistanceTransitive.isVertexTransitive {G : SimpleGraph V} (hG : G.IsDistanceTransitive) :
    G.IsVertexTransitive :=
  isVertexTransitive_iff.2 fun x y =>
    (hG.exists_iso_of_dist_eq (x := x) (y := x) (x' := y) (y' := y) (by simp)).imp
      fun _ hφ => hφ.1

/-- A distance-transitive graph is arc-transitive: adjacent vertices are at distance `1`. -/
theorem IsDistanceTransitive.isArcTransitive {G : SimpleGraph V} (hG : G.IsDistanceTransitive) :
    G.IsArcTransitive :=
  isArcTransitive_iff.2 fun _ _ _ _ h h' =>
    hG.exists_iso_of_dist_eq ((dist_eq_one_iff_adj.2 h).trans (dist_eq_one_iff_adj.2 h').symm)

end SimpleGraph
