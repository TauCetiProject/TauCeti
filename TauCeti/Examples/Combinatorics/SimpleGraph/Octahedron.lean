/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Set.Card.Arithmetic

/-!
# An Euler tour and a triangle decomposition of the octahedron

The octahedral graph is the complete tripartite graph with two vertices in each part.
Write the vertices as Aᵢ, Bⱼ and Cₖ, with indices modulo two. The four faces Aᵢ Bⱼ Cᵢ₊ⱼ
partition the edges, since any two of their indices determine the third. Starting with
A₀ B₀ C₀ A₀ and taking a detour around one other face at each vertex gives an Euler tour.
-/

public section

open SimpleGraph

namespace TauCeti.Examples.Octahedron

/-- All six vertices of the octahedron have degree four. -/
example (v : Fin 3 × Fin 2) : (completeEquipartiteGraph 3 2).degree v = 4 := by
  rw [degree_completeEquipartiteGraph]

/-- The face Aᵢ Bⱼ Cᵢ₊ⱼ, traversed once from Aᵢ. -/
def face (p : Fin 2 × Fin 2) : (completeEquipartiteGraph 3 2).Walk (0, p.1) (0, p.1) :=
  Walk.cons (v := (1, p.2)) (completeEquipartiteGraph_adj.mpr (by simp)) <|
  Walk.cons (v := (2, p.1 + p.2)) (completeEquipartiteGraph_adj.mpr (by simp)) <|
  Walk.cons (completeEquipartiteGraph_adj.mpr (by simp)) .nil

/-- The three vertices of a selected face in cyclic order, returning to the first. -/
@[simp] theorem face_support (p : Fin 2 × Fin 2) :
    (face p).support = [(0, p.1), (1, p.2), (2, p.1 + p.2), (0, p.1)] := by
  simp [face]

/-- Each face has three edges. -/
@[simp] theorem face_length (p : Fin 2 × Fin 2) : (face p).length = 3 := by
  simp [face]

/-- Each selected face is a triangle. -/
theorem face_isCycle (p : Fin 2 × Fin 2) : (face p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  simp [face]

/-- The four triangles share no edges. -/
theorem pairwise_disjoint_face_edgeSet :
    Pairwise fun i j => Disjoint (face i).edgeSet (face j).edgeSet := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  simp only [Walk.mem_edgeSet, face, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> simp at hj <;> grind

/-- The closed walk obtained by inserting the other three triangles into the first. -/
def tour : (completeEquipartiteGraph 3 2).Walk (0, 0) (0, 0) :=
  Walk.ofSupport (G := completeEquipartiteGraph 3 2)
    [(0, 0), (1, 1), (2, 1), (0, 0), (1, 0), (2, 1), (0, 1),
      (1, 0), (2, 0), (0, 1), (1, 1), (2, 0), (0, 0)] (by decide) (by decide)

/-- The vertex sequence of the tour, including the final return to A₀. -/
@[simp] theorem tour_support :
    tour.support = [(0, 0), (1, 1), (2, 1), (0, 0), (1, 0), (2, 1), (0, 1),
      (1, 0), (2, 0), (0, 1), (1, 1), (2, 0), (0, 0)] := by
  simp [tour]

/-- The tour takes twelve steps. -/
@[simp] theorem tour_length : tour.length = 12 := by
  simp [tour]

/-- The tour visits every edge exactly once. -/
theorem tour_isEulerian : tour.IsEulerian := by
  rw [Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet, Walk.isTrail_def]
  constructor
  · simp [Walk.edges_eq_zipWith_support]
  · rw [Set.encard_eq_coe_toFinset_card, ← edgeFinset, card_edgeFinset_completeEquipartiteGraph]
    simp [Nat.choose]

/-- The union of the four triangle edge sets is the entire octahedral graph. -/
theorem iUnion_face_edgeSet :
    (⋃ i, (face i).edgeSet) = (completeEquipartiteGraph 3 2).edgeSet := by
  refine Set.eq_of_subset_of_ncard_le (Set.iUnion_subset fun i => (face i).edges_subset_edgeSet) ?_
  have hcard (i) : (face i).edgeSet.ncard = 3 := by
    rw [(face_isCycle i).isTrail.ncard_edgeSet, face_length]
  rw [← tour_isEulerian.length_eq_ncard_edgeSet,
    Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) pairwise_disjoint_face_edgeSet,
    finsum_eq_sum_of_fintype]
  simp [hcard]

end TauCeti.Examples.Octahedron
