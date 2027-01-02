/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ThreeOrientation
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of 3-orientations

* The triangle is a simple triangulation without inner vertices. It has no inner edge, so it has
  exactly one 3-orientation, the empty one.
* The tetrahedron has one inner vertex and three inner edges. It has exactly one 3-orientation, in
  which the three edges leave the inner vertex.
* The octahedron has three inner vertices, which form a triangle. In every 3-orientation the edges
  between this triangle and the outer triangle point outwards, and the edges of the inner triangle
  form a directed cycle. The 3-orientation in which this cycle is clockwise is the one without a
  counterclockwise cycle. The left side of the counterclockwise cycle is the face of the inner
  triangle, which no path of the dual map leaves without crossing the cycle.
-/

public section

namespace TauCeti.Examples.ThreeOrientation

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SimpleBoundaryMap TauCeti.Examples.SmallMaps
open scoped Graph

/-! ### The triangle -/

/-- The triangle is a simple triangulation. -/
theorem isSimpleTriangulation_triangle : triangle.IsSimpleTriangulation 0 :=
  ⟨isPlanar_triangle, simple_multigraph_triangle, isSimpleBoundaryTriangulation_triangle⟩

/-- The triangle has no inner edge. -/
theorem edgeSet_innerGraph_triangle : E(triangle.innerGraph 0) = ∅ := by
  have hE := edgeCount_fin (n := 3) triangle
  have hp := isSimpleBoundaryTriangulation_triangle.edgeCount_add_three
    isPlanar_triangle.eulerChar_eq_two
  have h := isSimpleTriangulation_triangle.ncard_edgeSet_innerGraph
  exact (Set.ncard_eq_zero).1 (by omega)

-- The empty orientation is the only 3-orientation of the triangle.
example [Fintype E(triangle.innerGraph 0)] : ∃! o, triangle.IsThreeOrientation 0 o := by
  obtain ⟨o, ho⟩ := isSimpleTriangulation_triangle.exists_isThreeOrientation
  exact ⟨o, ho, fun o' _ ↦ Graph.Orientation.ext fun e ↦
    absurd e.property (by simp [edgeSet_innerGraph_triangle])⟩

/-! ### The tetrahedron -/

/-- The tetrahedron `A B C D`, drawn with `D` inside the triangle `A B C`. The darts `0`, `2`, `4`
go from `A` to `B`, `C` and back to `A` around the outer face, the darts `6`, `8`, `10` go from `A`,
`B`, `C` to `D`, and the opposite of an even dart `d` is `d + 1`. -/
def tetrahedron : CombinatorialMap (Fin 12) :=
  ofFacePerm
    (swap 0 2 * swap 2 4 * (swap 1 6 * swap 6 9) * (swap 3 8 * swap 8 11) *
      (swap 5 10 * swap 10 7))
    (swap 0 1 * swap 2 3 * swap 4 5 * (swap 6 7 * swap 8 9 * swap 10 11))
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The tetrahedron is planar. -/
theorem isPlanar_tetrahedron : tetrahedron.IsPlanar := by
  rw [isPlanar_iff_ofTwo, tetrahedron, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

/-- The tetrahedron is a simple triangulation. -/
theorem isSimpleTriangulation_tetrahedron : tetrahedron.IsSimpleTriangulation 0 := by
  refine ⟨isPlanar_tetrahedron, ?_, ?_⟩
  · simp only [simple_multigraph_iff, vertexOf_eq_vertexOf_iff]
    rw [tetrahedron, ofFacePerm_σ, ofFacePerm_α]
    decide +kernel
  · rw [isSimpleBoundaryTriangulation_iff_sameCycle, tetrahedron, ofFacePerm_σ, facePerm_ofFacePerm]
    decide +kernel

/-- The only inner vertex of the tetrahedron is the vertex `D` of the dart `7`. -/
theorem compl_boundaryVertices_tetrahedron :
    (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ = {tetrahedron.vertexOf 7} := by
  have hE := edgeCount_fin (n := 6) tetrahedron
  have hp := isSimpleTriangulation_tetrahedron.isSimpleBoundaryTriangulation.edgeCount_add_three
    isPlanar_tetrahedron.eulerChar_eq_two
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 (by omega :
    (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ.ncard = 1)
  have h7 : tetrahedron.vertexOf 7 ∈ (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ := by
    simp only [Set.mem_compl_iff, mem_boundaryVertices, faceOf_eq_faceOf_iff,
      vertexOf_eq_vertexOf_iff]
    rw [tetrahedron, facePerm_ofFacePerm, ofFacePerm_σ]
    decide +kernel
  rw [hv] at h7 ⊢
  rw [Set.mem_singleton_iff.1 h7]

-- The tetrahedron has three inner edges.
example : E(tetrahedron.innerGraph 0).ncard = 3 := by
  rw [isSimpleTriangulation_tetrahedron.ncard_edgeSet_innerGraph,
    compl_boundaryVertices_tetrahedron, Set.ncard_singleton]

-- In every 3-orientation of the tetrahedron, all the inner edges leave the inner vertex.
example [Fintype E(tetrahedron.innerGraph 0)] {o : (tetrahedron.innerGraph 0).Orientation}
    (ho : tetrahedron.IsThreeOrientation 0 o) (e : E(tetrahedron.innerGraph 0)) :
    (o.tail e).val = tetrahedron.vertexOf 7 :=
  compl_boundaryVertices_tetrahedron.subset (ho.tail_notMem_boundaryVertices e)

-- The tetrahedron has exactly one 3-orientation.
example [Fintype E(tetrahedron.innerGraph 0)] : ∃! o, tetrahedron.IsThreeOrientation 0 o := by
  obtain ⟨o, ho⟩ := isSimpleTriangulation_tetrahedron.exists_isThreeOrientation
  refine ⟨o, ho, fun o' ho' ↦ ho'.eq_of_subsingleton ho ?_⟩
  rw [compl_boundaryVertices_tetrahedron]
  exact Set.subsingleton_singleton

/-! ### The octahedron -/

/-- The octahedron, drawn with the triangle `a b c` inside the outer triangle `A B C`, where `a`,
`b`, `c` are not adjacent to `A`, `B`, `C` respectively. The darts `0`, `2`, `4` go from `A` to `B`,
`C` and back to `A` around the outer face. The darts `6`, `8` go from `a` to `B`, `C`, the darts
`10`, `12` from `b` to `C`, `A`, and the darts `14`, `16` from `c` to `A`, `B`. The darts `18`,
`20`, `22` go from `a` to `b`, `c` and back to `a`. The opposite of an even dart `d` is `d + 1`. -/
def octahedron : CombinatorialMap (Fin 24) :=
  ofFacePerm
    (swap 0 2 * swap 2 4 * (swap 1 15 * swap 15 16) * (swap 3 7 * swap 7 8) *
      (swap 5 11 * swap 11 12) * (swap 13 20 * swap 20 14) * (swap 17 22 * swap 22 6) *
      (swap 9 18 * swap 18 10) * (swap 19 23 * swap 23 21))
    (swap 0 1 * swap 2 3 * swap 4 5 * (swap 6 7 * swap 8 9 * swap 10 11) *
      (swap 12 13 * swap 14 15 * swap 16 17) * (swap 18 19 * swap 20 21 * swap 22 23))
    (isPerfectMatching_iff.2 ⟨by decide +kernel, by decide +kernel⟩)

/-- The dart opposite to each dart of the octahedron. -/
private def octahedronα : Fin 24 → Fin 24 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]

/-- The dart that follows each dart of the octahedron on the boundary of its face. -/
private def octahedronφ : Fin 24 → Fin 24 :=
  ![2, 15, 4, 7, 0, 11, 17, 8, 3, 18, 9, 12, 5, 20, 13, 16, 1, 22, 10, 23, 14, 19, 6, 21]

/-- The table of the edge involution of the octahedron. -/
private theorem octahedron_α (d : Fin 24) : octahedron.α d = octahedronα d := by
  rw [octahedron, ofFacePerm_α]
  revert d
  decide +kernel

/-- The table of the face permutation of the octahedron. -/
private theorem octahedron_facePerm (d : Fin 24) : octahedron.facePerm d = octahedronφ d := by
  rw [octahedron, facePerm_ofFacePerm]
  revert d
  decide +kernel

/-- The vertex of each dart of the octahedron. The vertices `A`, `B`, `C`, `a`, `b`, `c` are
numbered from `0` to `5`. -/
private def octahedronVertex : Fin 24 → Fin 6 :=
  ![0, 1, 1, 2, 2, 0, 3, 1, 3, 2, 4, 2, 4, 0, 5, 0, 5, 1, 3, 4, 4, 5, 5, 3]

/-- The face of each dart of the octahedron. The outer face `A B C` is `0`. -/
private def octahedronFace : Fin 24 → Fin 8 :=
  ![0, 1, 0, 2, 0, 3, 5, 2, 2, 6, 6, 3, 3, 4, 4, 1, 1, 5, 6, 7, 4, 7, 5, 7]

/-- The rotation of the octahedron in terms of the two tables. -/
private theorem octahedron_σ (d : Fin 24) : octahedron.σ d = octahedronφ (octahedronα d) := by
  rw [← octahedron_α, ← octahedron_facePerm, facePerm_apply, α_α]

/-- The table of the vertices is invariant under the rotation. -/
private theorem octahedronVertex_σ (d : Fin 24) :
    octahedronVertex (octahedron.σ d) = octahedronVertex d := by
  rw [octahedron_σ]
  revert d
  decide +kernel

/-- The table of the faces is invariant under the face permutation. -/
private theorem octahedronFace_facePerm (d : Fin 24) :
    octahedronFace (octahedron.facePerm d) = octahedronFace d := by
  rw [octahedron_facePerm]
  revert d
  decide +kernel

/-- The table of the vertices has six values. -/
private theorem ncard_range_octahedronVertex : (Set.range octahedronVertex).ncard = 6 := by
  have h : Function.Surjective octahedronVertex := by decide +kernel
  simp [h.range_eq, Set.ncard_univ]

/-- The table of the faces has eight values. -/
private theorem ncard_range_octahedronFace : (Set.range octahedronFace).ncard = 8 := by
  have h : Function.Surjective octahedronFace := by decide +kernel
  simp [h.range_eq, Set.ncard_univ]

/-- The octahedron is connected. -/
theorem isConnected_octahedron : octahedron.IsConnected := by
  refine octahedron.isConnected_iff_forall_invariant.2 ⟨inferInstance, fun p hσ hα ↦ ?_⟩
  have hφ (d : Fin 24) : p (octahedron.facePerm d) ↔ p d := by rw [facePerm_apply, hσ, hα]
  -- The map `next` follows the edge involution or the face permutation, and leads to the dart `0`.
  let next : Fin 24 → Fin 24 :=
    ![0, 0, 4, 2, 0, 4, 17, 6, 3, 8, 11, 12, 5, 12, 15, 16, 1, 16, 10, 23, 14, 20, 6, 22]
  have hnext (d : Fin 24) : p (next d) ↔ p d := by
    have h : ∀ d, next d = d ∨ next d = octahedronα d ∨ next d = octahedronφ d := by decide +kernel
    obtain h | h | h := h d
    · rw [h]
    · rw [h, ← octahedron_α, hα]
    · rw [h, ← octahedron_facePerm, hφ]
  have h0 (d : Fin 24) : p 0 ↔ p d := by
    have h := congrFun (Function.iterate_invariant (funext fun d ↦ propext (hnext d)) 7) d
    have hd : ∀ d, next^[7] d = 0 := by decide +kernel
    rw [Function.comp_apply, hd] at h
    exact iff_of_eq h
  exact fun d d' h ↦ (h0 d').1 ((h0 d).2 h)

/-- All the faces of the octahedron are triangles. -/
theorem faceDegree_octahedron (d : Fin 24) : octahedron.faceDegree d = 3 := by
  rw [faceDegree_def]
  refine Function.minimalPeriod_eq_prime ?_ ?_
  · rw [Function.IsPeriodicPt, Function.IsFixedPt]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, octahedron_facePerm]
    revert d
    decide +kernel
  · rw [Function.IsFixedPt, octahedron_facePerm]
    revert d
    decide +kernel

/-- The octahedron has `8` faces. -/
theorem faceCount_octahedron : octahedron.faceCount = 8 := by
  have hE := edgeCount_fin (n := 12) octahedron
  have hF := octahedron.mul_faceCount_eq_two_mul_edgeCount faceDegree_octahedron
  omega

/-- The octahedron has `6` vertices: it has at least `6` by the table of the vertices, and at most
`6` by Euler's formula. -/
theorem vertexCount_octahedron : octahedron.vertexCount = 6 := by
  have hE := edgeCount_fin (n := 12) octahedron
  have hF := faceCount_octahedron
  have hV : 6 ≤ octahedron.vertexCount := by
    rw [← ncard_range_octahedronVertex, vertexCount_def]
    exact octahedron.σ.ncard_range_le_orbitCount octahedronVertex_σ
  have hχ := isConnected_octahedron.eulerChar_le_two
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount] at hχ
  omega

/-- The octahedron is planar: it has `6` vertices, `12` edges and `8` faces. -/
theorem isPlanar_octahedron : octahedron.IsPlanar := by
  refine octahedron.isPlanar_iff.2 ⟨isConnected_octahedron, ?_⟩
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_octahedron,
    edgeCount_fin (n := 12) octahedron, faceCount_octahedron]
  norm_num

/-- Two darts of the octahedron start at the same vertex iff this is the case in the table. -/
private theorem octahedron_vertexOf_eq_iff {d d' : Fin 24} :
    octahedron.vertexOf d = octahedron.vertexOf d' ↔ octahedronVertex d = octahedronVertex d' := by
  rw [vertexOf_eq_vertexOf_iff]
  refine octahedron.σ.sameCycle_iff_apply_eq octahedronVertex_σ ?_
  rw [← vertexCount_def, vertexCount_octahedron, ncard_range_octahedronVertex]

/-- Two darts of the octahedron lie in the same face iff this is the case in the table. -/
private theorem octahedron_faceOf_eq_iff {d d' : Fin 24} :
    octahedron.faceOf d = octahedron.faceOf d' ↔ octahedronFace d = octahedronFace d' := by
  rw [faceOf_eq_faceOf_iff]
  refine octahedron.facePerm.sameCycle_iff_apply_eq octahedronFace_facePerm ?_
  rw [← faceCount_def, faceCount_octahedron, ncard_range_octahedronFace]

/-- The octahedron is a simple triangulation. -/
theorem isSimpleTriangulation_octahedron : octahedron.IsSimpleTriangulation 0 := by
  refine isSimpleTriangulation_iff_forall_faceDegree_eq.2
    ⟨isPlanar_octahedron, octahedron.simple_multigraph_iff.2 fun d d' h h' ↦ ?_,
      faceDegree_octahedron⟩
  rw [octahedron_vertexOf_eq_iff] at h
  rw [octahedron_vertexOf_eq_iff, octahedron_α, octahedron_α] at h'
  revert d d'
  decide +kernel

/-! ### The 3-orientations of the octahedron -/

/-- The inner graph of the octahedron has finitely many edges. -/
noncomputable instance : Fintype E(octahedron.innerGraph 0) := Fintype.ofFinite _

/-- The vertices of the outer face are `A`, `B` and `C`. -/
private theorem octahedron_mem_boundaryVertices_iff {d : Fin 24} :
    octahedron.vertexOf d ∈ octahedron.boundaryVertices (octahedron.faceOf 0) ↔
      octahedronVertex d < 3 := by
  simp only [mem_boundaryVertices, octahedron_faceOf_eq_iff, octahedron_vertexOf_eq_iff]
  revert d
  decide +kernel

/-- The darts `6`, …, `23` are those of the inner edges. -/
theorem octahedron_edgeOf_mem_iff {d : Fin 24} :
    octahedron.edgeOf d ∈ E(octahedron.innerGraph 0) ↔ 6 ≤ d := by
  simp only [edgeOf_mem_edgeSet_innerGraph_iff, ne_eq, octahedron_faceOf_eq_iff, octahedron_α]
  revert d
  decide +kernel

/-- The octahedron has no loops. -/
instance : (octahedron.innerGraph 0).Loopless :=
  have := isSimpleTriangulation_octahedron.simple
  Graph.Loopless.anti (octahedron.innerGraph_le 0)

variable {o : (octahedron.innerGraph 0).Orientation}

/-- The darts `23`, `21`, `19` go around the inner triangle of the octahedron with the face of this
triangle on their left. An orientation that they follow has a counterclockwise cycle. -/
theorem octahedron_hasCounterclockwiseCycle (h19 : octahedron.FollowsOrientation o 19)
    (h21 : octahedron.FollowsOrientation o 21) (h23 : octahedron.FollowsOrientation o 23) :
    octahedron.HasCounterclockwiseCycle 0 o := by
  refine hasCounterclockwiseCycle_iff_exists.2 ⟨3, ![23, 21, 19], ?_, fun i ↦ ?_, 0, fun h ↦ ?_⟩
  · simp only [isSimpleCycle_iff, Function.Injective, Function.comp_apply,
      octahedron_vertexOf_eq_iff, octahedron_α]
    decide +kernel
  · fin_cases i
    exacts [h23, h21, h19]
  -- Crossing the three edges of the inner triangle is the only way to leave its face.
  have hface : ∀ d, octahedronFace d = 7 ∨ octahedronFace (octahedronα d) = 7 →
      ∃ i : Fin 3, ![23, 21, 19] i = d ∨ ![23, 21, 19] i = octahedronα d := by decide +kernel
  have h := h.apply_eq (h := (· = octahedron.faceOf 23)) fun d hd ↦ propext <| by
    have hd' : ¬ (octahedronFace d = 7 ∨ octahedronFace (octahedronα d) = 7) := fun h ↦ by
      obtain ⟨i, hi⟩ := hface d h
      refine hd ⟨i, (octahedron.edgeOf_eq_edgeOf_iff.2 ?_).symm⟩
      rwa [octahedron_α]
    have h7 : octahedronFace 23 = 7 := by decide +kernel
    rw [octahedron_α, octahedron_faceOf_eq_iff, octahedron_faceOf_eq_iff, h7]
    tauto
  exact absurd (octahedron_faceOf_eq_iff.1 (h.mp rfl)) (by decide +kernel)

/-- In a 3-orientation of the octahedron, the edges between the outer and the inner triangle leave
the inner triangle. -/
private theorem octahedron_followsOrientation_of_outer (ho : octahedron.IsThreeOrientation 0 o)
    {d : Fin 24} (hd : 6 ≤ d) (hdα : octahedronVertex (octahedronα d) < 3) :
    octahedron.FollowsOrientation o d :=
  ho.followsOrientation_of_vertexOf_α_mem (octahedron_edgeOf_mem_iff.2 hd) <| by
    rwa [octahedron_α, octahedron_mem_boundaryVertices_iff]

/-- At each vertex of the inner triangle, a 3-orientation of the octahedron has exactly one outgoing
edge of this triangle. Here `x` and `y` are the darts from the vertex to the outer triangle, and `z`
and `w` are the other two darts. -/
private theorem octahedron_followsOrientation_iff_not (ho : octahedron.IsThreeOrientation 0 o)
    {x y z w : Fin 24} (hx : 6 ≤ x ∧ octahedronVertex (octahedronα x) < 3)
    (hy : 6 ≤ y ∧ octahedronVertex (octahedronα y) < 3)
    (hd : ∀ d, octahedronVertex d = octahedronVertex x ↔ d = x ∨ d = y ∨ d = z ∨ d = w) :
    octahedron.FollowsOrientation o z ↔ ¬ octahedron.FollowsOrientation o w := by
  have hFx := octahedron_followsOrientation_of_outer ho hx.1 hx.2
  have hFy := octahedron_followsOrientation_of_outer ho hy.1 hy.2
  have h := ho.outdegree_eq_three ⟨octahedron.vertexOf x, by simp⟩
    (ho.vertexOf_notMem_boundaryVertices hFx)
  rw [outdegree_eq_ncard (octahedron.innerGraph_le 0)] at h
  simp only [octahedron_vertexOf_eq_iff] at h
  constructor
  · -- Every vertex has four darts, so they do not all follow `o`.
    intro hz hw
    have hall (d : Fin 24) (hdx : octahedronVertex d = octahedronVertex x) :
        octahedron.FollowsOrientation o d := by
      obtain rfl | rfl | rfl | rfl := (hd d).1 hdx
      exacts [hFx, hFy, hz, hw]
    have h4 : ∀ x, {d | octahedronVertex d = octahedronVertex x}.ncard = 4 := by
      simp only [Set.ncard_eq_toFinset_card']
      decide +kernel
    simp only [and_iff_left_of_imp (hall _), h4] at h
    omega
  · -- The darts `x` and `y` are not enough.
    intro hw
    by_contra hz
    have hsub : {d | octahedronVertex d = octahedronVertex x ∧ octahedron.FollowsOrientation o d} ⊆
        {x, y} := by
      rintro d ⟨hdx, hdo⟩
      obtain rfl | rfl | rfl | rfl := (hd d).1 hdx
      exacts [.inl rfl, .inr rfl, absurd hdo hz, absurd hdo hw]
    have := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le x {y})
    rw [Set.ncard_singleton] at this
    omega

/-- In a 3-orientation of the octahedron, the three edges of the inner triangle form a directed
cycle. -/
theorem octahedron_followsOrientation_inner (ho : octahedron.IsThreeOrientation 0 o) :
    (octahedron.FollowsOrientation o 20 ↔ ¬ octahedron.FollowsOrientation o 19) ∧
    (octahedron.FollowsOrientation o 21 ↔ octahedron.FollowsOrientation o 19) ∧
    (octahedron.FollowsOrientation o 22 ↔ ¬ octahedron.FollowsOrientation o 19) ∧
    (octahedron.FollowsOrientation o 23 ↔ octahedron.FollowsOrientation o 19) ∧
    (octahedron.FollowsOrientation o 18 ↔ ¬ octahedron.FollowsOrientation o 19) := by
  have hα {d : Fin 24} (hd : 6 ≤ d) := followsOrientation_α_iff (o := o)
    (octahedron.innerGraph_le 0) (octahedron_edgeOf_mem_iff.2 hd)
  have h₁ := hα (d := 18) (by decide)
  have h₂ := hα (d := 20) (by decide)
  have h₃ := hα (d := 22) (by decide)
  simp only [octahedron_α, show octahedronα 18 = 19 by decide, show octahedronα 20 = 21 by decide,
    show octahedronα 22 = 23 by decide] at h₁ h₂ h₃
  have h₄ := octahedron_followsOrientation_iff_not ho (x := 10) (y := 12) (z := 20) (w := 19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₅ := octahedron_followsOrientation_iff_not ho (x := 14) (y := 16) (z := 22) (w := 21)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto

/-- Two 3-orientations of the octahedron that the dart `19` does not follow are equal. -/
theorem octahedron_eq_of_not_followsOrientation {o' : (octahedron.innerGraph 0).Orientation}
    (ho : octahedron.IsThreeOrientation 0 o) (ho' : octahedron.IsThreeOrientation 0 o')
    (h19 : ¬ octahedron.FollowsOrientation o 19) (h19' : ¬ octahedron.FollowsOrientation o' 19) :
    o = o' := by
  refine eq_of_forall_followsOrientation (octahedron.innerGraph_le 0) fun d hd ↦ ?_
  have hd6 : 6 ≤ d := octahedron_edgeOf_mem_iff.1 hd.edgeOf_mem
  have hd3 : ¬ octahedronVertex d < 3 :=
    octahedron_mem_boundaryVertices_iff.not.1 (ho.vertexOf_notMem_boundaryVertices hd)
  by_cases hdα : octahedronVertex (octahedronα d) < 3
  · exact octahedron_followsOrientation_of_outer ho' hd6 hdα
  have hcases : ∀ d : Fin 24, 6 ≤ d → ¬ octahedronVertex d < 3 →
      ¬ octahedronVertex (octahedronα d) < 3 →
        d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 := by decide +kernel
  obtain ⟨-, h21, -, h23, -⟩ := octahedron_followsOrientation_inner ho
  obtain ⟨h20, -, h22, -, h18⟩ := octahedron_followsOrientation_inner ho'
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hcases d hd6 hd3 hdα
  exacts [h18.2 h19', absurd hd h19, h20.2 h19', absurd (h21.1 hd) h19, h22.2 h19',
    absurd (h23.1 hd) h19]

/-- **The counterclockwise 3-orientation of the octahedron.** A 3-orientation of the octahedron has
a counterclockwise cycle iff the edges of the inner triangle are directed counterclockwise, along
the darts `23`, `21`, `19`. -/
theorem octahedron_hasCounterclockwiseCycle_iff (ho : octahedron.IsThreeOrientation 0 o) :
    octahedron.HasCounterclockwiseCycle 0 o ↔ octahedron.FollowsOrientation o 19 := by
  have hccw {o : (octahedron.innerGraph 0).Orientation} (ho : octahedron.IsThreeOrientation 0 o)
      (h : octahedron.FollowsOrientation o 19) : octahedron.HasCounterclockwiseCycle 0 o := by
    obtain ⟨-, h21, -, h23, -⟩ := octahedron_followsOrientation_inner ho
    exact octahedron_hasCounterclockwiseCycle h (h21.2 h) (h23.2 h)
  refine ⟨fun h ↦ ?_, hccw ho⟩
  by_contra h19
  -- The dart `19` does not follow the 3-orientation without a counterclockwise cycle, so it is `o`.
  obtain ⟨o', ⟨ho', hmin⟩, -⟩ := isSimpleTriangulation_octahedron
    |>.existsUnique_isThreeOrientation_and_not_hasCounterclockwiseCycle
  exact hmin (octahedron_eq_of_not_followsOrientation ho ho' h19 (mt (hccw ho') hmin) ▸ h)

-- The octahedron has a 3-orientation with a counterclockwise cycle and one without.
example : (∃ o, octahedron.IsThreeOrientation 0 o ∧ octahedron.HasCounterclockwiseCycle 0 o) ∧
    ∃ o, octahedron.IsThreeOrientation 0 o ∧ ¬ octahedron.HasCounterclockwiseCycle 0 o := by
  classical
  obtain ⟨o, ⟨ho, hmin⟩, -⟩ := isSimpleTriangulation_octahedron
    |>.existsUnique_isThreeOrientation_and_not_hasCounterclockwiseCycle
  refine ⟨?_, o, ho, hmin⟩
  -- Without a counterclockwise cycle, the inner triangle is directed along `18`, `20`, `22`.
  -- Reverse this cycle.
  have h19 := (octahedron_hasCounterclockwiseCycle_iff ho).not.1 hmin
  obtain ⟨h20, -, h22, -, h18⟩ := octahedron_followsOrientation_inner ho
  have hc : octahedron.IsSimpleCycle ![18, 20, 22] := by
    simp only [isSimpleCycle_iff, Function.Injective, Function.comp_apply,
      octahedron_vertexOf_eq_iff, octahedron_α]
    decide +kernel
  have hfollow (i : Fin 3) : octahedron.FollowsOrientation o (![18, 20, 22] i) := by
    fin_cases i
    exacts [h18.2 h19, h20.2 h19, h22.2 h19]
  have ho' := ho.isThreeOrientation_iff_outdegree_eq.2 (hc.outdegree_reverseOn hfollow)
  have h18α : octahedron.α 18 = 19 := by simp [octahedron_α, octahedronα]
  refine ⟨_, ho', (octahedron_hasCounterclockwiseCycle_iff ho').2 ?_⟩
  rw [followsOrientation_reverseOn_iff _ (octahedron_edgeOf_mem_iff.2 (by decide)),
    ite_eq_left ⟨0, octahedron.edgeOf_eq_edgeOf_iff.2 (.inr h18α.symm)⟩, ← h18α, α_α]
  exact h18.2 h19

end TauCeti.Examples.ThreeOrientation
