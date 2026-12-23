/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of bipartite maps and quadrangulations

* The path of two edges is a planar quadrangulation with one face. It is bipartite and has two
  edges and three vertices.
* The map on the torus with one vertex and two loops is a connected quadrangulation with one face,
  but it is not bipartite: planarity is needed for a map with faces of even degree to be bipartite.
* The loop is planar with two faces of degree `1`, and is not bipartite, although its simple graph,
  which has a single vertex, is bipartite.
-/

public section

namespace TauCeti.Examples.BipartiteMap

open Equiv TauCeti.CombinatorialMap

/-- The map on four darts with rotation `σ` and edge involution `(0 1)(2 3)`. -/
def ofFinFour (σ : Perm (Fin 4)) : CombinatorialMap (Fin 4) where
  σ := σ
  α := swap 0 1 * swap 2 3
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The path of two edges: its middle vertex has the darts `1` and `2`. -/
def path : CombinatorialMap (Fin 4) := ofFinFour (swap 1 2)

/-- The map on the torus with one vertex, two edges and one face. -/
def torus : CombinatorialMap (Fin 4) := ofFinFour (swap 0 2 * swap 2 1 * swap 1 3)

/-- The loop: one vertex and one edge on the sphere. -/
def loop : CombinatorialMap (Fin 2) where
  σ := swap 0 1
  α := swap 0 1
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-! ### The path of two edges -/

/-- The path of two edges is planar. -/
theorem isPlanar_path : path.IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two]
  decide +kernel

/-- The only face of the path of two edges goes twice along each edge, so it has degree `4`. -/
theorem isQuadrangulation_path : path.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_def, facePerm_def,
    ← Perm.cycleLenOf_eq_minimalPeriod]
  decide +kernel

example : path.IsBipartite :=
  isPlanar_path.isBipartite_of_isQuadrangulation isQuadrangulation_path

-- One face, hence two edges and three vertices.
example : path.faceCount = 1 ∧ path.edgeCount = 2 ∧ path.vertexCount = 3 := by
  have hE := path.two_mul_edgeCount
  have hF := isQuadrangulation_path.edgeCount_eq
  have hV := isPlanar_path.vertexCount_eq_of_isQuadrangulation isQuadrangulation_path
  rw [Nat.card_fin] at hE
  omega

/-! ### The torus with one vertex -/

/-- The torus map is connected. -/
theorem isConnected_torus : torus.IsConnected := by
  rw [← isConnected_toPermutationTriple_iff _ (Equiv.refl _), toPermutationTriple_refl]
  decide +kernel

/-- The only face of the torus map has degree `4`. -/
theorem isQuadrangulation_torus : torus.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_def, facePerm_def,
    ← Perm.cycleLenOf_eq_minimalPeriod]
  decide +kernel

/-- The torus map has loops, so it is not bipartite. -/
theorem not_isBipartite_torus : ¬ torus.IsBipartite := by
  rw [isBipartite_iff_exists_dart_coloring]
  decide +kernel

example : ¬ torus.IsPlanar := fun h ↦
  not_isBipartite_torus (h.isBipartite_of_isQuadrangulation isQuadrangulation_torus)

-- Genus one, one face, two edges and one vertex.
example : torus.genus = 1 ∧ torus.faceCount = 1 ∧ torus.edgeCount = 2 ∧ torus.vertexCount = 1 := by
  have hg : torus.genus = 1 := by
    rw [← genus_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
      ← PermutationTriple.computedGenus_eq]
    decide +kernel
  have hE := torus.two_mul_edgeCount
  have hF := isQuadrangulation_torus.edgeCount_eq
  have hV := isConnected_torus.vertexCount_sub_edgeCount_add_faceCount
  rw [Nat.card_fin] at hE
  omega

/-! ### The loop -/

/-- Both faces of the loop have degree `1`. -/
theorem faceDegree_loop (d : Fin 2) : loop.faceDegree d = 1 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

example : loop.IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two]
  decide +kernel

example : loop.faceCount = 2 := by
  have hE := loop.two_mul_edgeCount
  have hF := mul_faceCount_eq_two_mul_edgeCount faceDegree_loop
  rw [Nat.card_fin] at hE
  omega

-- A face of odd degree prevents a two-colouring.
example : ¬ loop.IsBipartite := fun h ↦ by
  have := h.even_faceDegree 0
  rw [faceDegree_loop] at this
  exact absurd this (by decide)

-- The simple graph of the loop has no edge, so it is bipartite.
example : loop.graph.IsBipartite := by
  have hv (v w : loop.Vertex) : v = w := by
    obtain ⟨d, rfl⟩ := loop.vertexOf_surjective v
    obtain ⟨d', rfl⟩ := loop.vertexOf_surjective w
    rw [vertexOf_eq_vertexOf_iff]
    revert d d'
    decide +kernel
  exact ⟨.mk (fun _ ↦ 0) fun h ↦ absurd (hv _ _) h.ne⟩

end TauCeti.Examples.BipartiteMap
