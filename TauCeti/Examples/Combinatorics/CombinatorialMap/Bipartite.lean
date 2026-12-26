/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Examples.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of bipartite maps and quadrangulations

* The path of two edges, which is the map `cherry` of the examples of contour maps, is a planar
  quadrangulation with one face. It is bipartite and has two edges and three vertices.
* The map on the torus with one vertex and two loops is a connected quadrangulation with one face,
  but it is not bipartite: planarity is needed for a map with faces of even degree to be bipartite.
* The loop is planar with two faces of degree `1`, and is not bipartite, although its simple graph,
  which has a single vertex, is bipartite.
-/

public section

namespace TauCeti.Examples.BipartiteMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.ContourMap TauCeti.Examples.SmallMaps

/-! ### The path of two edges -/

/-- The path of two edges is planar, since it is a tree. -/
theorem isPlanar_cherry : cherry.IsPlanar := (isContourMap_cherry.isTree two_ne_zero).isPlanar

/-- The only face of the path of two edges goes twice along each edge, so it has degree `4`. -/
theorem isQuadrangulation_cherry : cherry.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_def, isContourMap_cherry.facePerm_eq,
    ← Perm.cycleLenOf_eq_minimalPeriod]
  decide +kernel

example : cherry.IsBipartite :=
  isPlanar_cherry.isBipartite_of_isQuadrangulation isQuadrangulation_cherry

-- One face, hence two edges and three vertices.
example : cherry.faceCount = 1 ∧ cherry.edgeCount = 2 ∧ cherry.vertexCount = 3 := by
  have hE := cherry.edgeCount_fin
  have hF := isQuadrangulation_cherry.edgeCount_eq
  have hV := isPlanar_cherry.vertexCount_eq_of_isQuadrangulation isQuadrangulation_cherry
  omega

/-! ### The torus with one vertex -/

/-- The only face of the torus map has degree `4`. -/
theorem isQuadrangulation_torus : torus.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_def, facePerm_def, torus_σ, torus_α,
    ← Perm.cycleLenOf_eq_minimalPeriod]
  decide +kernel

/-- The torus map has loops, so it is not bipartite. -/
theorem not_isBipartite_torus : ¬ torus.IsBipartite := by
  rw [isBipartite_iff_exists_dart_coloring, torus_σ, torus_α]
  decide +kernel

example : ¬ torus.IsPlanar := fun h ↦
  not_isBipartite_torus (h.isBipartite_of_isQuadrangulation isQuadrangulation_torus)

-- One face, two edges and one vertex, by Euler's formula in genus one.
example : torus.faceCount = 1 ∧ torus.edgeCount = 2 ∧ torus.vertexCount = 1 := by
  have hg := genus_torus
  have hE := torus.two_mul_edgeCount
  have hF := isQuadrangulation_torus.edgeCount_eq
  have hV := isConnected_torus.vertexCount_sub_edgeCount_add_faceCount
  rw [Nat.card_fin] at hE
  omega

/-! ### The loop -/

/-- Both faces of the loop have degree `1`. -/
theorem faceDegree_loop (d : Fin 2) : loop.faceDegree d = 1 := by
  rw [faceDegree_def, facePerm_def, loop_σ, loop_α, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

example : loop.faceCount = 2 := by
  have hE := loop.two_mul_edgeCount
  have hF := mul_faceCount_eq_two_mul_edgeCount faceDegree_loop
  rw [Nat.card_fin] at hE
  omega

-- A planar map with a face of odd degree is not bipartite.
example : ¬ loop.IsBipartite := by
  simp [isPlanar_loop.isBipartite_iff, faceDegree_loop]

-- The simple graph of the loop has no edge, so it is bipartite.
example : loop.graph.IsBipartite := by
  have hv (v w : loop.Vertex) : v = w := by
    obtain ⟨d, rfl⟩ := loop.vertexOf_surjective v
    obtain ⟨d', rfl⟩ := loop.vertexOf_surjective w
    rw [vertexOf_eq_vertexOf_iff, loop_σ]
    revert d d'
    decide +kernel
  exact ⟨.mk (fun _ ↦ 0) fun h ↦ absurd (hv _ _) h.ne⟩

end TauCeti.Examples.BipartiteMap
