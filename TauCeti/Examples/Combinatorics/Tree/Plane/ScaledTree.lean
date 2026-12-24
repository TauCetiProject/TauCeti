/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.ScaledTree

/-!
# Examples of plane trees as metric spaces

A tree with one vertex is a point for every edge length. In the cherry, whose root has two children
and no other descendants, the children are at distance `2` from each other and `1` from the root.
When the cherry hangs from a new root, its leaves `[1, 1]` and `[1, 2]` are still at distance `2`,
not `|u| + |v| = 4`: the path between them goes through their most recent common ancestor `[1]`, not
through the root.

For edges of length `0`, distinct vertices are at distance `0`, so the vertices only form a
pseudometric space, and the separation quotient is a point.
-/

public section

namespace TauCeti.Examples.ScaledTree

open MeasureTheory PlaneTree TauCeti.ScaledTree

/-- The tree whose root has two children, without children. -/
def cherry : PlaneTree Unit := node () [leaf (), leaf ()]

theorem vertices_cherry : cherry.vertices = [[], [1], [2]] := by
  simp [cherry]

/-- The tree whose root has one child, at which a cherry is attached. -/
def plantedCherry : PlaneTree Unit := node () [cherry]

theorem vertices_plantedCherry : plantedCherry.vertices = [[], [1], [1, 1], [1, 2]] := by
  simp [plantedCherry, vertices_cherry]

/-- A tree with one vertex is a point, whatever the edge length. -/
example (a : ℝ) : Subsingleton (ScaledTree (leaf ()) a) :=
  inferInstance

/-- The two leaves of the cherry are at distance `2`. -/
example : dist (vertex cherry 1 ⟨[1], by simp [vertices_cherry]⟩)
    (vertex cherry 1 ⟨[2], by simp [vertices_cherry]⟩) = 2 := by
  norm_num

/-- They are at distance `1` from the root. -/
example : dist (root cherry 1) (vertex cherry 1 ⟨[1], by simp [vertices_cherry]⟩) = 1 ∧
    dist (root cherry 1) (vertex cherry 1 ⟨[2], by simp [vertices_cherry]⟩) = 1 := by
  norm_num

/-- The leaves `[1, 1]` and `[1, 2]` of the planted cherry are at distance `2`, not `4`. -/
example : dist (vertex plantedCherry 1 ⟨[1, 1], by simp [vertices_plantedCherry]⟩)
    (vertex plantedCherry 1 ⟨[1, 2], by simp [vertices_plantedCherry]⟩) = 2 := by
  norm_num

/-- With edges of length `0`, two distinct vertices are at pseudodistance `0`. -/
example : dist (ScaledVertexPseudo.equiv cherry 0 ⟨[1], by simp [vertices_cherry]⟩)
    (ScaledVertexPseudo.equiv cherry 0 ⟨[2], by simp [vertices_cherry]⟩) = 0 ∧
      ScaledVertexPseudo.equiv cherry 0 ⟨[1], by simp [vertices_cherry]⟩ ≠
        ScaledVertexPseudo.equiv cherry 0 ⟨[2], by simp [vertices_cherry]⟩ := by
  simp

/-- In the tree with two vertices, with edges of length `1`, the vertices are at distance `1`, and
each has mass `1 / 2`. -/
example (u : TreeVertex (node () [leaf ()])) :
    dist (root (node () [leaf ()]) 1) (vertex (node () [leaf ()]) 1 ⟨[1], by simp⟩) = 1 ∧
      (uniformVertex (node () [leaf ()]) 1 : Measure (ScaledTree (node () [leaf ()]) 1))
        {vertex (node () [leaf ()]) 1 u} = 1 / 2 := by
  classical
  refine ⟨by simp, ?_⟩
  rw [uniformVertex_apply]
  simp only [Set.mem_singleton_iff, (injective_vertex _ one_ne_zero).eq_iff]
  rw [Finset.card_eq_one.2 ⟨u, by ext; simp⟩]
  simp

end TauCeti.Examples.ScaledTree
