/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Logic.Relation
public import TauCeti.Analysis.Convex.Between
public import TauCeti.Analysis.Convex.Combination
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Geometry.Polygon.RegularProjection
public import TauCeti.LinearAlgebra.AffineSpace.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Triangle.Chart
import Mathlib.Basic.Sign.Defs

/-!
# Δ-moves and combinatorial equivalence of polygons

A *Δ-move* (Burde–Zieschang, Definition 1.6; Lickorish, Chapter 1) changes a closed polygon `k`
across a triangle `D` one of whose sides is an edge `u` of `k`: if `D ∩ k = u`, then `u` is
replaced by the other two sides of `D`. The inverse operation `Δ⁻¹` removes a vertex in the same
way. Two polygonal knots are *combinatorially equivalent* (Burde–Zieschang, Definition 1.7) when
a finite sequence of Δ- and Δ⁻¹-moves transforms one into the other; for knots in `ℝ³` or `S³`
this is the same as being ambient isotopic (Burde–Zieschang, Proposition 1.10). That
combinatorially equivalent polygons are ambient isotopic is
`TauCeti.SimplePolygon.CombinatoriallyEquivalent.exists_ambientIsotopy_image_boundary`, in
`TauCeti.Geometry.Polygon.AmbientIsotopy`; the converse is not formalized.

Polygons are Mathlib's `Polygon P n`, cyclic lists of vertices. The Δ-move across edge `i` with new
vertex `c` is `Polygon.insertVertex`, which puts `c` between vertex `i` and the next one; it
replaces edge `i` by the two segments through `c` (`Polygon.boundary_insertVertex`). Its condition,
`Polygon.IsDeltaMove`, asks that the edge's endpoints and `c` be affinely independent, so that they
span a genuine triangle `D`, and that every other edge meet `D` only at the endpoints of edge `i`.
This form is symmetric between the two polygons. For a simple polygon it is exactly
the textbook condition `D ∩ k = u` (`Polygon.isDeltaMove_iff_of_isSimple`), and for a simple
polygon after the move it is exactly the condition `D ∩ k' = v ∪ w` of the inverse move
(`Polygon.isDeltaMove_iff_of_isSimple_insertVertex`). A Δ-move keeps a polygon simple, and so does
its inverse (`Polygon.IsDeltaMove.isSimple_insertVertex_iff`).

Δ-moves across a degenerate triangle `D` are also admitted. For a Δ-move between simple polygons
such a triangle is the edge `u` itself, and the move subdivides `u` at a point `c` of it; this is
the elementary move `TauCeti.SimplePolygon.IsElementaryMove.subdivide`.

The vertex labels of `Polygon P n` carry a base point that the polygonal knot does not have.
Relabelling the vertices cyclically, `Polygon.rotate`, gives the same oriented polygon, and it is
the last kind of elementary move on `TauCeti.SimplePolygon`. The equivalence relation generated
by the three, `TauCeti.SimplePolygon.CombinatoriallyEquivalent`, is combinatorial equivalence of
oriented polygonal knots when the ambient space is `ℝ³`. For example, a triangle becomes the
parallelogram it spans by a Δ-move (`Affine.Triangle.isDeltaMove_parallelogram`).

The condition can be checked in coordinates on the plane of the triangle: through an injective
affine map `R × R →ᵃ[R] P` (`Polygon.isDeltaMove_of_chart`), and in particular through the chart
`TauCeti.triangleChart`, which sends the standard triangle onto the triangle of the move
(`Polygon.IsDeltaMove.closedInterior_eq_image`).

## Main definitions

* `Polygon.IsDeltaMove`: the condition for inserting a vertex to be a Δ-move.
* `TauCeti.SimplePolygon.deltaMove`: the simple polygon obtained by a Δ-move.
* `TauCeti.SimplePolygon.IsElementaryMove`: a cyclic relabelling, a Δ-move, or a subdivision of an
  edge of a simple polygon.
* `TauCeti.SimplePolygon.CombinatoriallyEquivalent`: the equivalence relation they generate.

## Main results

* `Polygon.IsDeltaMove.closedInterior_inter_boundary` and
  `Polygon.IsDeltaMove.closedInterior_inter_boundary_insertVertex`: the triangle meets the polygon
  before the move in `u`, and after the move in `v ∪ w`.
* `Polygon.isDeltaMove_iff_of_isSimple` and `Polygon.isDeltaMove_iff_of_isSimple_insertVertex`:
  the converses, for simple polygons.
* `Polygon.IsDeltaMove.isSimple_insertVertex_iff`: a Δ-move keeps a polygon simple, and so does
  its inverse.
* `Polygon.IsDeltaMove.exists_smul_vsub_and_sign_eq`: projected coincidences on the inserted
  sides over an external edge have nonzero heights of the same sign.
* `Polygon.IsDeltaMove.pos_smul_vsub_iff`: the positive-height witness agrees at the two sides.
* `Affine.Triangle.isDeltaMove_parallelogram`: a triangle `abd` becomes the parallelogram `abcd` by
  a Δ-move across its edge `bd`.

## References

* G. Burde, H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5 (2003),
  Chapter 1 §B, Definitions 1.6 and 1.7 and Proposition 1.10.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 1.
-/

public section

open Set Function

namespace Polygon

variable {R V P : Type*} {n : ℕ}

/-! ### The Δ-move condition -/

section Condition

variable [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]
  (poly : Polygon P n) (i : Fin n) (c : P)

variable (R) in
/-- Inserting the vertex `c` after vertex `i` is a **Δ-move**: the endpoints `a`, `b` of edge `i`
and `c` are affinely independent, so they span a triangle `D` (`Polygon.IsDeltaMove.triangle`), and
every other edge meets `D` only at `a` or `b`. Then edge `i` is replaced by the other two sides of
`D`.

This condition is symmetric between the polygon before and after the move. For a simple polygon
it is the textbook condition that `D` meets the polygon exactly in edge `i`
(`Polygon.isDeltaMove_iff_of_isSimple`), and for a simple polygon after the move it is the
condition of the inverse move (`Polygon.isDeltaMove_iff_of_isSimple_insertVertex`). -/
structure IsDeltaMove : Prop where
  /-- The endpoints of edge `i` and the new vertex are affinely independent. -/
  affineIndependent : AffineIndependent R ![poly i, poly (finRotate n i), c]
  /-- Every edge other than edge `i` meets the triangle only at the endpoints of edge `i`. -/
  edgeSet_inter_subset : ∀ ⦃k : Fin n⦄, k ≠ i →
    poly.edgeSet R k ∩ (⟨_, affineIndependent⟩ : Affine.Triangle R P).closedInterior ⊆
      {poly i, poly (finRotate n i)}

variable {poly i c}

/-- The triangle of a Δ-move, spanned by the endpoints of the edge and the new vertex. -/
def IsDeltaMove.triangle (h : poly.IsDeltaMove R i c) : Affine.Triangle R P :=
  ⟨_, h.affineIndependent⟩

@[simp]
theorem IsDeltaMove.triangle_points (h : poly.IsDeltaMove R i c) :
    h.triangle.points = ![poly i, poly (finRotate n i), c] :=
  (rfl)

/-- Every edge other than edge `i` meets the triangle of a Δ-move only at the endpoints of edge
`i`. -/
theorem IsDeltaMove.edgeSet_inter_closedInterior_subset (h : poly.IsDeltaMove R i c) {k : Fin n}
    (hk : k ≠ i) :
    poly.edgeSet R k ∩ h.triangle.closedInterior ⊆ {poly i, poly (finRotate n i)} :=
  h.edgeSet_inter_subset hk

end Condition

section IsSimple

variable [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]
  {poly : Polygon P n} {i : Fin n} (c : P)

/-- In a simple polygon with a vertex `c` inserted after vertex `i`, a point of an old edge `k`
lying on the first new edge is vertex `i`, and edge `k` is the edge before vertex `i`. -/
private theorem eq_and_finRotate_eq_of_isSimple_insertVertex
    (hq : (poly.insertVertex i c).IsSimple R) {k : Fin n} (hk : k ≠ i) {x : P}
    (hxk : x ∈ poly.edgeSet R k) (hx : x ∈ affineSegment R (poly i) c) :
    x = poly i ∧ finRotate n k = i := by
  have hne : i.succ.succAbove k ≠ i.castSucc := by
    rw [← Fin.succAbove_succ_self]
    exact Fin.succAbove_right_injective.ne hk
  rw [← poly.edgeSet_insertVertex_succAbove i c hk] at hxk
  rw [← poly.edgeSet_insertVertex_castSucc_self i c] at hx
  rcases hq.eq_vertex_of_mem_edgeSet hne hxk hx with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · rw [Fin.finRotate_succ_succAbove_of_ne hk, ← Fin.succAbove_succ_self] at h₁
    exact ⟨by rwa [insertVertex_apply_castSucc_self] at h₂,
      (Fin.succAbove_right_injective h₁).symm⟩
  · rw [finRotate_apply, Fin.coeSucc_eq_succ] at h₁
    exact absurd h₁ (Fin.succAbove_ne _ _)

/-- In a simple polygon with a vertex `c` inserted after vertex `i`, a point of an old edge `k`
lying on the second new edge is the vertex after `i`, and edge `k` is the edge after it. -/
private theorem eq_and_eq_finRotate_of_isSimple_insertVertex
    (hq : (poly.insertVertex i c).IsSimple R) {k : Fin n} (hk : k ≠ i) {x : P}
    (hxk : x ∈ poly.edgeSet R k) (hx : x ∈ affineSegment R c (poly (finRotate n i))) :
    x = poly (finRotate n i) ∧ k = finRotate n i := by
  have hne : i.succ.succAbove k ≠ i.succ := Fin.succAbove_ne _ _
  rw [← poly.edgeSet_insertVertex_succAbove i c hk] at hxk
  rw [← poly.edgeSet_insertVertex_succ_self i c] at hx
  rcases hq.eq_vertex_of_mem_edgeSet hne hxk hx with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · rw [Fin.finRotate_succ_succAbove_of_ne hk] at h₁
    exact absurd h₁.symm (Fin.succAbove_ne _ _)
  · rw [Fin.finRotate_succ_eq_succ_succAbove] at h₁
    have hk' := Fin.succAbove_right_injective h₁
    subst hk'
    exact ⟨by rwa [insertVertex_apply_succAbove] at h₂, rfl⟩

end IsSimple

/-! ### Δ-moves -/

section DeltaMove

variable [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]
  {poly : Polygon P n} {i : Fin n} {c : P}

section Distinctness

variable [Nontrivial R]

namespace IsDeltaMove

variable (h : poly.IsDeltaMove R i c)
include h

/-- The two endpoints of the edge replaced by a Δ-move are distinct. -/
theorem left_ne_right : poly i ≠ poly (finRotate n i) := by
  simpa using h.affineIndependent.injective.ne (a₁ := 0) (a₂ := 1) (by decide)

/-- The new vertex of a Δ-move differs from the start of the replaced edge. -/
theorem left_ne_apex : poly i ≠ c := by
  simpa using h.affineIndependent.injective.ne (a₁ := 0) (a₂ := 2) (by decide)

/-- The new vertex of a Δ-move differs from the end of the replaced edge. -/
theorem apex_ne_right : c ≠ poly (finRotate n i) := by
  simpa using h.affineIndependent.injective.ne (a₁ := 2) (a₂ := 1) (by decide)

/-- The end of the replaced edge is not on the first new edge. -/
theorem right_notMem_affineSegment : poly (finRotate n i) ∉ affineSegment R (poly i) c := by
  intro hx
  have hx' : poly (finRotate n i) ∈ affineSpan R
      ((![poly i, poly (finRotate n i), c] : Fin 3 → P) '' {0, 2}) := by
    simpa using affineSegment_subset_affineSpan R (poly i) c hx
  have := (h.affineIndependent.mem_affineSpan_iff 1 {0, 2}).1 hx'
  norm_num at this

/-- The start of the replaced edge is not on the second new edge. -/
theorem left_notMem_affineSegment : poly i ∉ affineSegment R c (poly (finRotate n i)) := by
  intro hx
  have hx' : poly i ∈ affineSpan R
      ((![poly i, poly (finRotate n i), c] : Fin 3 → P) '' {2, 1}) := by
    simpa using affineSegment_subset_affineSpan R c (poly (finRotate n i)) hx
  have := (h.affineIndependent.mem_affineSpan_iff 0 {2, 1}).1 hx'
  norm_num at this

end IsDeltaMove

end Distinctness

section Boundary

namespace IsDeltaMove

variable (h : poly.IsDeltaMove R i c)
include h

section

variable [ZeroLEOneClass R]

/-- The two new edges meet only at the new vertex. -/
theorem affineSegment_inter_affineSegment :
    affineSegment R (poly i) c ∩ affineSegment R c (poly (finRotate n i)) = {c} :=
  h.affineIndependent.comm_right.affineSegment_inter_eq_endpoint

end

variable [IsOrderedRing R]

/-- The replaced edge is a side of the triangle of a Δ-move. -/
theorem edgeSet_subset_closedInterior : poly.edgeSet R i ⊆ h.triangle.closedInterior :=
  (h.triangle.closedInterior_face_eq_affineSegment (i := 0) (j := 1)
    (by decide)).symm.subset.trans (h.triangle.closedInterior_face_subset_closedInterior _)

/-- The first new edge is a side of the triangle of a Δ-move. -/
theorem affineSegment_left_subset_closedInterior :
    affineSegment R (poly i) c ⊆ h.triangle.closedInterior :=
  (h.triangle.closedInterior_face_eq_affineSegment (i := 0) (j := 2)
    (by decide)).symm.subset.trans (h.triangle.closedInterior_face_subset_closedInterior _)

/-- The second new edge is a side of the triangle of a Δ-move. -/
theorem affineSegment_right_subset_closedInterior :
    affineSegment R c (poly (finRotate n i)) ⊆ h.triangle.closedInterior :=
  (h.triangle.closedInterior_face_eq_affineSegment (i := 2) (j := 1)
    (by decide)).symm.subset.trans (h.triangle.closedInterior_face_subset_closedInterior _)

/-- Before a Δ-move, the triangle meets the polygon exactly in the edge it replaces: `D ∩ k = u`
in Burde–Zieschang, Definition 1.6. -/
theorem closedInterior_inter_boundary :
    h.triangle.closedInterior ∩ poly.boundary R = poly.edgeSet R i := by
  refine Subset.antisymm (fun x ⟨hxT, hx⟩ => ?_) fun x hx =>
    ⟨h.edgeSet_subset_closedInterior hx, mem_iUnion.2 ⟨i, hx⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  by_cases hki : k = i
  · exact hki ▸ hk
  · rcases h.edgeSet_inter_closedInterior_subset hki ⟨hk, hxT⟩ with rfl | rfl
    exacts [left_mem_affineSegment _ _ _, right_mem_affineSegment _ _ _]

/-- After a Δ-move, the triangle meets the polygon exactly in the two new edges: `D ∩ k' = v ∪ w`,
the condition for the inverse move. -/
theorem closedInterior_inter_boundary_insertVertex :
    h.triangle.closedInterior ∩ (poly.insertVertex i c).boundary R =
      affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i)) := by
  rw [boundary_insertVertex]
  refine Subset.antisymm (fun x ⟨hxT, hx⟩ => ?_) fun x hx => ⟨?_, .inr hx⟩
  · rcases hx with hx | hx
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      rcases h.edgeSet_inter_closedInterior_subset hk ⟨hxk, hxT⟩ with rfl | rfl
      exacts [.inl (left_mem_affineSegment _ _ _), .inr (right_mem_affineSegment _ _ _)]
    · exact hx
  · rcases hx with hx | hx
    exacts [h.affineSegment_left_subset_closedInterior hx,
      h.affineSegment_right_subset_closedInterior hx]

end IsDeltaMove

variable [IsOrderedRing R]

/-- **The textbook form of a Δ-move.** For a simple polygon, inserting `c` after vertex `i` is a
Δ-move exactly when the edge's endpoints and `c` span a triangle meeting the polygon exactly in
edge `i` (Burde–Zieschang, Definition 1.6). -/
theorem isDeltaMove_iff_of_isSimple (hp : poly.IsSimple R) :
    poly.IsDeltaMove R i c ↔ ∃ h : AffineIndependent R ![poly i, poly (finRotate n i), c],
      (⟨_, h⟩ : Affine.Triangle R P).closedInterior ∩ poly.boundary R = poly.edgeSet R i := by
  refine ⟨fun h => ⟨h.affineIndependent, h.closedInterior_inter_boundary⟩,
    fun ⟨hind, heq⟩ => ⟨hind, fun k hk x ⟨hxk, hxT⟩ => ?_⟩⟩
  have hxi : x ∈ poly.edgeSet R i := heq ▸ ⟨hxT, mem_iUnion.2 ⟨k, hxk⟩⟩
  rcases hp.eq_vertex_of_mem_edgeSet hk hxk hxi with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inl rfl, .inr rfl]

/-- **The textbook form of an inverse Δ-move.** For a polygon that is simple after `c` is inserted
after vertex `i`, the insertion is a Δ-move exactly when the endpoints of edge `i` and `c` span a
triangle meeting the new polygon exactly in the two new edges, which is the condition for removing
`c` again by a `Δ⁻¹`-move. -/
theorem isDeltaMove_iff_of_isSimple_insertVertex (hq : (poly.insertVertex i c).IsSimple R) :
    poly.IsDeltaMove R i c ↔ ∃ h : AffineIndependent R ![poly i, poly (finRotate n i), c],
      (⟨_, h⟩ : Affine.Triangle R P).closedInterior ∩ (poly.insertVertex i c).boundary R =
        affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i)) := by
  refine ⟨fun h => ⟨h.affineIndependent, h.closedInterior_inter_boundary_insertVertex⟩,
    fun ⟨hind, heq⟩ => ⟨hind, fun k hk x ⟨hxk, hxT⟩ => ?_⟩⟩
  have hx : x ∈ affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i)) :=
    heq ▸ ⟨hxT, by rw [boundary_insertVertex]; exact .inl (mem_iUnion₂.2 ⟨k, hk, hxk⟩)⟩
  rcases hx with hx | hx
  · exact .inl (eq_and_finRotate_eq_of_isSimple_insertVertex c hq hk hxk hx).1
  · exact .inr (eq_and_eq_finRotate_of_isSimple_insertVertex c hq hk hxk hx).1

end Boundary

section Simplicity

variable [IsOrderedRing R]

namespace IsDeltaMove

variable (h : poly.IsDeltaMove R i c)
include h

/-- **The inverse of a Δ-move keeps a polygon simple.** If the polygon is simple after a Δ-move, it
was simple before. -/
theorem isSimple_of_isSimple_insertVertex (hq : (poly.insertVertex i c).IsSimple R) :
    poly.IsSimple R := by
  have := AddTorsor.nontrivial_of_ne R V (hq.hasNondegenerateEdges 0)
  refine ⟨fun k => ?_, fun k₁ k₂ x hne hx₁ hx₂ => ?_⟩
  · by_cases hk : k = i
    · exact hk ▸ h.left_ne_right
    · have := hq.hasNondegenerateEdges (i.succ.succAbove k)
      rwa [Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
        insertVertex_apply_succAbove] at this
  -- A point shared by an old edge `k` and edge `i` is an endpoint of edge `i`, and the new edge
  -- through that endpoint locates edge `k` next to edge `i`.
  have key {k : Fin n} (hk : k ≠ i) (hxk : x ∈ poly.edgeSet R k) (hxi : x ∈ poly.edgeSet R i) :
      (i = finRotate n k ∧ x = poly i) ∨ (k = finRotate n i ∧ x = poly k) := by
    rcases h.edgeSet_inter_closedInterior_subset hk
        ⟨hxk, h.edgeSet_subset_closedInterior hxi⟩ with rfl | rfl
    · exact .inl ⟨(eq_and_finRotate_eq_of_isSimple_insertVertex c hq hk hxk
        (left_mem_affineSegment _ _ _)).2.symm, rfl⟩
    · obtain ⟨-, rfl⟩ := eq_and_eq_finRotate_of_isSimple_insertVertex c hq hk hxk
        (right_mem_affineSegment _ _ _)
      exact .inr ⟨rfl, rfl⟩
  by_cases h₁ : k₁ = i
  · subst h₁
    exact (key (Ne.symm hne) hx₂ hx₁).symm
  by_cases h₂ : k₂ = i
  · subst h₂
    exact key h₁ hx₁ hx₂
  -- Two old edges meet in the new polygon as they did in the old one.
  rw [← poly.edgeSet_insertVertex_succAbove i c h₁] at hx₁
  rw [← poly.edgeSet_insertVertex_succAbove i c h₂] at hx₂
  rcases hq.eq_vertex_of_mem_edgeSet (Fin.succAbove_right_injective.ne hne) hx₁ hx₂ with
    ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [Fin.finRotate_succ_succAbove_of_ne h₁] at e
    exact .inl ⟨Fin.succAbove_right_injective e, insertVertex_apply_succAbove _ _ _ _⟩
  · rw [Fin.finRotate_succ_succAbove_of_ne h₂] at e
    exact .inr ⟨Fin.succAbove_right_injective e, insertVertex_apply_succAbove _ _ _ _⟩

/-- **A Δ-move keeps a polygon simple.** -/
theorem isSimple_insertVertex (hp : poly.IsSimple R) :
    (poly.insertVertex i c).IsSimple R := by
  have := AddTorsor.nontrivial_of_ne R V (hp.hasNondegenerateEdges i)
  exact hp.insertVertex h.left_ne_apex h.apex_ne_right h.affineSegment_inter_affineSegment
    (fun _ hk _ hx ↦ h.edgeSet_inter_closedInterior_subset hk
      ⟨hx.1, hx.2.elim (fun hx ↦ h.affineSegment_left_subset_closedInterior hx)
        (fun hx ↦ h.affineSegment_right_subset_closedInterior hx)⟩)

/-- **A Δ-move keeps a polygon simple, and so does its inverse.** -/
theorem isSimple_insertVertex_iff :
    (poly.insertVertex i c).IsSimple R ↔ poly.IsSimple R :=
  ⟨h.isSimple_of_isSimple_insertVertex, h.isSimple_insertVertex⟩

end IsDeltaMove

end Simplicity

end DeltaMove

section Apex

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V] [Module R V]
  {poly : Polygon V n} {i : Fin n} {c : V}

/-- Moving the apex of a Δ-move inside its triangle gives another Δ-move, provided the new
apex does not lie on the affine line of the replaced edge. -/
theorem IsDeltaMove.of_mem_closedInterior (h : poly.IsDeltaMove R i c) {c' : V}
    (hc' : c' ∈ h.triangle.closedInterior)
    (hne : c' ∉ affineSpan R {poly i, poly (finRotate n i)}) :
    poly.IsDeltaMove R i c' := by
  have hconv : Convex R h.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have hind : AffineIndependent R ![poly i, poly (finRotate n i), c'] :=
    affineIndependent_of_ne_of_mem_of_mem_of_notMem h.left_ne_right
      (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) hne
  refine ⟨hind, fun k hk x hx ↦ h.edgeSet_inter_closedInterior_subset hk ⟨hx.1, ?_⟩⟩
  have hsub : (⟨_, hind⟩ : Affine.Triangle R V).closedInterior ⊆ h.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine convexHull_min ?_ hconv
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact h.edgeSet_subset_closedInterior (left_mem_affineSegment _ _ _)
    · exact h.edgeSet_subset_closedInterior (right_mem_affineSegment _ _ _)
    · exact hc'
  exact hsub hx.2

end Apex

/-! ### Δ-moves in a chart of the plane -/

section Chart

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V] [Module R V]
  [AddTorsor V P]

/-- A Δ-move read in a chart of the plane: the vertices of the edge and the new vertex are the
images under an injective affine map `φ` of affinely independent points `x`, `y`, `z`, and every
other edge meets the image of their convex hull only at the images of `x` and `y`. -/
theorem isDeltaMove_of_chart {m : ℕ} {q : Polygon P m} {j : Fin m} {w : P}
    {φ : R × R →ᵃ[R] P} (hφ : Injective φ) {x y z : R × R}
    (hx : q j = φ x) (hy : q (finRotate m j) = φ y) (hz : w = φ z)
    (hind : AffineIndependent R ![x, y, z])
    (hedge : ∀ k ≠ j, q.edgeSet R k ∩ φ '' convexHull R {x, y, z} ⊆ φ '' {x, y}) :
    q.IsDeltaMove R j w := by
  have hind' : AffineIndependent R ![q j, q (finRotate m j), w] := by
    rw [hx, hy, hz]
    convert hind.map' φ hφ using 1
    funext k
    fin_cases k <;> rfl
  refine ⟨hind', fun k hk => ?_⟩
  rw [Affine.Triangle.closedInterior_eq_image_convexHull _ (x := x) (y := y) (z := z)
    (by rw [← hx, ← hy, ← hz]), hx, hy, ← image_pair]
  exact hedge k hk

variable {poly : Polygon P n} {i : Fin n} {c : P}

/-- The triangle of a Δ-move is the image of the standard triangle under the chart
`TauCeti.triangleChart` of its plane. -/
theorem IsDeltaMove.closedInterior_eq_image (h : poly.IsDeltaMove R i c) :
    h.triangle.closedInterior = TauCeti.triangleChart R (poly i) (poly (finRotate n i)) c ''
      convexHull R {((0 : R), (0 : R)), (1, 0), (0, 1)} :=
  Affine.Triangle.closedInterior_eq_image_convexHull _
    (by rw [IsDeltaMove.triangle_points, TauCeti.triangleChart_apply_zero_zero,
      TauCeti.triangleChart_apply_one_zero, TauCeti.triangleChart_apply_zero_one])

end Chart

end Polygon

namespace Affine.Triangle

variable {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- Inserting a vertex `c` after vertex `1` of a triangle `abd` gives the quadrilateral `abcd`. -/
theorem toPolygon_insertVertex_one (t : Affine.Triangle R P) (c : P) :
    t.toPolygon.insertVertex 1 c = ⟨![t.points 0, t.points 1, c, t.points 2]⟩ :=
  congrArg Polygon.mk <| (Polygon.insertVertex_vertices _ _ _).trans <| funext fun j => by
    fin_cases j <;> rfl

variable [PartialOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
/-- A point of the triangle `bdc`, where `c = b + (d - a)`, is `a + (w₀ + w₂) • u + (w₁ + w₂) • v`
for the sides `u = b - a` and `v = d - a` and barycentric weights `w` of the triangle. -/
private lemma exists_weights_of_mem_closedInterior_parallelogram {a b d x : P}
    (hind : AffineIndependent R ![b, d, (d -ᵥ a) +ᵥ b])
    (hx : x ∈ (⟨_, hind⟩ : Affine.Triangle R P).closedInterior) :
    ∃ w : Fin 3 → R, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 + w 2 = 1 ∧
      x -ᵥ a = (w 0 + w 2) • (b -ᵥ a) + (w 1 + w 2) • (d -ᵥ a) := by
  obtain ⟨w, hw, hw01, rfl⟩ := hx
  refine ⟨w, fun j => (hw01 j).1, by rwa [Fin.sum_univ_three] at hw, ?_⟩
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w _ hw a,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [vadd_vsub_assoc, add_comm (d -ᵥ a), smul_add, add_smul, add_smul]
  abel

/-- **A triangle becomes a parallelogram by a Δ-move.** For a triangle with vertices `a`, `b`, `d`,
inserting the fourth vertex `c = b + (d - a)` of the parallelogram after `b` is a Δ-move across the
edge `bd`, turning the triangle `abd` into the parallelogram `abcd`
(`Affine.Triangle.toPolygon_insertVertex_one`). -/
theorem isDeltaMove_parallelogram (t : Affine.Triangle R P) :
    t.toPolygon.IsDeltaMove R 1 ((t.points 2 -ᵥ t.points 0) +ᵥ t.points 1) := by
  set a := t.points 0 with ha
  set b := t.points 1 with hb
  set d := t.points 2 with hd
  set c := (d -ᵥ a) +ᵥ b
  -- Measured from `a`, the sides `u = b - a` and `v = d - a` are linearly independent.
  have hli : LinearIndependent R ![b -ᵥ a, d -ᵥ a] := by
    convert ((affineIndependent_iff_linearIndependent_vsub R _ 0).1 t.independent).comp
      ![⟨1, by decide⟩, ⟨2, by decide⟩] (by decide) using 1
    ext j
    fin_cases j <;> rfl
  -- Measured from `b`, the sides `d - b = v - u` and `c - b = v` of the triangle `bdc` are
  -- linearly independent.
  have hind := hli.affineIndependent_vsub_vadd
  have hpoints : t.toPolygon.vertices = t.points := rfl
  have h01 : finRotate 3 0 = 1 := by decide
  have h12 : finRotate 3 1 = 2 := by decide
  have h20 : finRotate 3 2 = 0 := by decide
  refine ⟨by rwa [hpoints, h12], fun k hk x ⟨hxk, hxT⟩ => ?_⟩
  obtain ⟨w, hw0, hw1, hx⟩ :=
    exists_weights_of_mem_closedInterior_parallelogram hind hxT
  rw [Polygon.edgeSet, hpoints] at hxk
  rw [hpoints, h12]
  have hk' : k = 0 ∨ k = 2 := by
    revert hk
    fin_cases k <;> decide
  rcases hk' with rfl | rfl
  · -- The edge `ab`: a point `a + s • u` of it in the triangle has `w₁ = w₂ = 0`, so it is `b`.
    rw [h01, ← ha, ← hb] at hxk
    obtain ⟨s, -, rfl⟩ := hxk
    rw [AffineMap.lineMap_vsub_left] at hx
    obtain ⟨-, h⟩ := LinearIndependent.pair_iff.1 hli (w 0 + w 2 - s) (w 1 + w 2) (by
      rw [sub_smul, hx]
      abel)
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (hw0 1) (hw0 2)).1 h
    rw [h₁, h₂, add_zero, add_zero] at hw1
    left
    rw [← vsub_left_cancel_iff (p := a), AffineMap.lineMap_vsub_left, hx, h₁, h₂, hw1]
    simp only [add_zero, zero_smul, one_smul]
    rfl
  · -- The edge `da`: a point `a + s • v` of it in the triangle has `w₀ = w₂ = 0`, so it is `d`.
    rw [h20, ← ha, ← hd] at hxk
    obtain ⟨s, -, rfl⟩ := hxk
    rw [AffineMap.lineMap_vsub_right] at hx
    obtain ⟨h, -⟩ := LinearIndependent.pair_iff.1 hli (w 0 + w 2) (w 1 + w 2 - (1 - s)) (by
      rw [sub_smul, hx]
      abel)
    obtain ⟨h₀, h₂⟩ := (add_eq_zero_iff_of_nonneg (hw0 0) (hw0 2)).1 h
    rw [h₀, h₂, add_zero, zero_add] at hw1
    right
    rw [mem_singleton_iff, ← vsub_left_cancel_iff (p := a), AffineMap.lineMap_vsub_right, hx, h₀,
      h₂, hw1]
    simp only [add_zero, zero_smul, one_smul, zero_add]
    rfl

end Affine.Triangle

namespace TauCeti

namespace SimplePolygon

variable {R V P : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- The simple polygon obtained from `p` by the Δ-move inserting `c` after vertex `i`. -/
@[expose] def deltaMove (p : SimplePolygon R P) (i : Fin p.numVertices) (c : P)
    (h : p.toPolygon.IsDeltaMove R i c) : SimplePolygon R P where
  numVertices := p.numVertices + 1
  toPolygon := p.toPolygon.insertVertex i c
  isSimple := h.isSimple_insertVertex p.isSimple

@[simp]
theorem deltaMove_numVertices (p : SimplePolygon R P) (i : Fin p.numVertices) (c : P)
    (h : p.toPolygon.IsDeltaMove R i c) : (p.deltaMove i c h).numVertices = p.numVertices + 1 :=
  rfl

@[simp]
theorem deltaMove_toPolygon (p : SimplePolygon R P) (i : Fin p.numVertices) (c : P)
    (h : p.toPolygon.IsDeltaMove R i c) :
    (p.deltaMove i c h).toPolygon = p.toPolygon.insertVertex i c :=
  rfl

/-- The **elementary moves** on simple polygons: a cyclic relabelling of the vertices, which keeps
the oriented polygon, a Δ-move, and a degenerate Δ-move, which subdivides an edge. The inverse
moves are not listed separately; the equivalence relation
`TauCeti.SimplePolygon.CombinatoriallyEquivalent` they generate is symmetric.

A degenerate Δ-move is one whose triangle `D` collapses to a segment. If the result is to be a
simple polygon again, the new vertex `c` lies on the edge `u` it replaces, so `D = u` and
`D ∩ k = u` holds automatically; the move subdivides `u` at `c`, and its inverse removes a vertex
at which the polygon does not turn. -/
inductive IsElementaryMove : SimplePolygon R P → SimplePolygon R P → Prop
  /-- Relabel the vertices cyclically. -/
  | rotate (p : SimplePolygon R P) : IsElementaryMove p p.rotate
  /-- Replace an edge by the other two sides of a triangle meeting the polygon only in that edge. -/
  | deltaMove (p : SimplePolygon R P) (i : Fin p.numVertices) (c : P)
      (h : p.toPolygon.IsDeltaMove R i c) : IsElementaryMove p (p.deltaMove i c h)
  /-- Subdivide an edge at one of its points, a degenerate Δ-move. -/
  | subdivide (p : SimplePolygon R P) (i : Fin p.numVertices) (c : P)
      (hc : c ∈ p.toPolygon.edgeSet R i) (hq : (p.toPolygon.insertVertex i c).IsSimple R) :
      IsElementaryMove p (p.insertVertex i c hq)

/-- **Combinatorial equivalence** of simple polygons (Burde–Zieschang, Definition 1.7): the
equivalence relation generated by Δ-moves, including the degenerate ones that subdivide an edge,
and cyclic relabellings. For simple polygons in `ℝ³`,
the polygonal presentations of oriented knots, it coincides with ambient isotopy of oriented knots
(Burde–Zieschang, Proposition 1.10). One direction is
`TauCeti.SimplePolygon.CombinatoriallyEquivalent.exists_ambientIsotopy_image_boundary`; the
converse is not formalized. -/
def CombinatoriallyEquivalent : SimplePolygon R P → SimplePolygon R P → Prop :=
  Relation.EqvGen IsElementaryMove

namespace CombinatoriallyEquivalent

/-- Combinatorial equivalence is an equivalence relation. -/
theorem equivalence : Equivalence (CombinatoriallyEquivalent (R := R) (P := P)) :=
  Relation.EqvGen.equivalence _

@[refl]
theorem refl (p : SimplePolygon R P) : CombinatoriallyEquivalent p p :=
  Relation.EqvGen.refl p

@[symm]
theorem symm {p q : SimplePolygon R P} (h : CombinatoriallyEquivalent p q) :
    CombinatoriallyEquivalent q p :=
  Relation.EqvGen.symm _ _ h

@[trans]
theorem trans {p q r : SimplePolygon R P} (h : CombinatoriallyEquivalent p q)
    (h' : CombinatoriallyEquivalent q r) : CombinatoriallyEquivalent p r :=
  Relation.EqvGen.trans _ _ _ h h'

/-- The induction principle for combinatorial equivalence: a relation that holds for every
elementary move and is reflexive, symmetric and transitive along combinatorial equivalence holds
for every combinatorially equivalent pair. -/
theorem induction {motive : SimplePolygon R P → SimplePolygon R P → Prop}
    (move : ∀ {p q : SimplePolygon R P}, IsElementaryMove p q → motive p q)
    (refl : ∀ p : SimplePolygon R P, motive p p)
    (symm : ∀ {p q : SimplePolygon R P}, CombinatoriallyEquivalent p q → motive p q → motive q p)
    (trans : ∀ {p q r : SimplePolygon R P}, CombinatoriallyEquivalent p q →
      CombinatoriallyEquivalent q r → motive p q → motive q r → motive p r)
    {p q : SimplePolygon R P} (h : CombinatoriallyEquivalent p q) : motive p q :=
  Relation.EqvGen.rec (motive := fun p q _ => motive p q) (fun _ _ => move) refl (fun _ _ => symm)
    (fun _ _ _ => trans) h

end CombinatoriallyEquivalent

/-- An elementary move is a combinatorial equivalence. -/
theorem IsElementaryMove.combinatoriallyEquivalent {p q : SimplePolygon R P}
    (h : IsElementaryMove p q) : CombinatoriallyEquivalent p q :=
  Relation.EqvGen.rel _ _ h

/-- A simple polygon is combinatorially equivalent to its cyclic relabelling. -/
theorem combinatoriallyEquivalent_rotate (p : SimplePolygon R P) :
    CombinatoriallyEquivalent p p.rotate :=
  (IsElementaryMove.rotate p).combinatoriallyEquivalent

/-- A simple polygon is combinatorially equivalent to the result of a Δ-move on it. -/
theorem combinatoriallyEquivalent_deltaMove (p : SimplePolygon R P) (i : Fin p.numVertices)
    (c : P) (h : p.toPolygon.IsDeltaMove R i c) :
    CombinatoriallyEquivalent p (p.deltaMove i c h) :=
  (IsElementaryMove.deltaMove p i c h).combinatoriallyEquivalent

/-- A simple polygon is combinatorially equivalent to the result of subdividing one of its edges. -/
theorem combinatoriallyEquivalent_subdivide (p : SimplePolygon R P) (i : Fin p.numVertices)
    (c : P) (hc : c ∈ p.toPolygon.edgeSet R i) (hq : (p.toPolygon.insertVertex i c).IsSimple R) :
    CombinatoriallyEquivalent p (p.insertVertex i c hq) :=
  (IsElementaryMove.subdivide p i c hc hq).combinatoriallyEquivalent

end SimplePolygon

end TauCeti

/-! ### Projection heights on the inserted sides -/

namespace Polygon

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
  {n : ℕ} {poly : Polygon P n} {p₀ : P} {d : V}

/-- Points on the two inserted sides sharing projections with one external edge have nonzero
separations parallel to d of the same sign, if that edge contains neither old endpoint. -/
theorem IsDeltaMove.exists_smul_vsub_and_sign_eq {i j : Fin n} {c : P}
    (hΔ : poly.IsDeltaMove ℝ i c)
    (ha : poly i ∉ poly.edgeSet ℝ j)
    (hb : poly (finRotate n i) ∉ poly.edgeSet ℝ j)
    {r₀ r₁ s₀ s₁ : ℝ}
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Icc (0 : ℝ) 1)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hπ₀ : projAlong ℝ p₀ d (AffineMap.lineMap (poly i) c r₀) =
      projAlong ℝ p₀ d (poly.edgePath ℝ j s₀))
    (hπ₁ : projAlong ℝ p₀ d (AffineMap.lineMap c (poly (finRotate n i)) r₁) =
      projAlong ℝ p₀ d (poly.edgePath ℝ j s₁)) :
    d ≠ 0 ∧ ∃ h₀ h₁ : ℝ,
      h₀ • d = AffineMap.lineMap (poly i) c r₀ -ᵥ poly.edgePath ℝ j s₀ ∧
      h₁ • d = AffineMap.lineMap c (poly (finRotate n i)) r₁ -ᵥ poly.edgePath ℝ j s₁ ∧
      h₀ ≠ 0 ∧ h₁ ≠ 0 ∧ SignType.sign h₀ = SignType.sign h₁ := by
  have hji : j ≠ i := by
    rintro rfl
    exact ha (apply_mem_edgeSet_self ℝ poly _)
  have hdisj : ∀ z ∈ hΔ.triangle.closedInterior,
      z ∉ affineSegment ℝ (poly j) (poly (finRotate n j)) := by
    intro z hz hzj
    rcases hΔ.edgeSet_inter_closedInterior_subset hji ⟨hzj, hz⟩ with rfl | rfl
    exacts [ha hzj, hb hzj]
  have hxD := hΔ.affineSegment_left_subset_closedInterior ⟨r₀, hr₀, rfl⟩
  have hyD := hΔ.affineSegment_right_subset_closedInterior ⟨r₁, hr₁, rfl⟩
  have hxj : poly.edgePath ℝ j s₀ ∈ poly.edgeSet ℝ j := ⟨s₀, hs₀, rfl⟩
  have hyj : poly.edgePath ℝ j s₁ ∈ poly.edgeSet ℝ j := ⟨s₁, hs₁, rfl⟩
  obtain ⟨h₀, hh₀⟩ := projAlong_eq_projAlong_iff.mp hπ₀
  obtain ⟨h₁, hh₁⟩ := projAlong_eq_projAlong_iff.mp hπ₁
  have hd : d ≠ 0 := by
    intro hz
    have heq := vsub_eq_zero_iff_eq.mp (by simpa only [hz, smul_zero] using hh₀.symm)
    exact hdisj _ hxD (heq.symm ▸ hxj)
  have hh₀ne : h₀ ≠ 0 := by
    intro h
    have heq := vsub_eq_zero_iff_eq.mp (by simpa only [h, zero_smul] using hh₀.symm)
    exact hdisj _ hxD (heq.symm ▸ hxj)
  have hh₁ne : h₁ ≠ 0 := by
    intro h
    have heq := vsub_eq_zero_iff_eq.mp (by simpa only [h, zero_smul] using hh₁.symm)
    exact hdisj _ hyD (heq.symm ▸ hyj)
  have hpos := hΔ.triangle.pos_iff_pos_of_disjoint hdisj hxD hyD hxj hyj hh₀ hh₁
  refine ⟨hd, h₀, h₁, hh₀, hh₁, hh₀ne, hh₁ne, ?_⟩
  by_cases h₀pos : 0 < h₀
  · exact (sign_pos h₀pos).trans (sign_pos (hpos.mp h₀pos)).symm
  · have h₁n : ¬ 0 < h₁ := fun h => h₀pos (hpos.mpr h)
    exact (sign_neg (lt_of_le_of_ne (not_lt.mp h₀pos) hh₀ne)).trans
      (sign_neg (lt_of_le_of_ne (not_lt.mp h₁n) hh₁ne)).symm

/-- The positive-separation witness agrees at the two inserted sides of a delta move. -/
theorem IsDeltaMove.pos_smul_vsub_iff {i j : Fin n} {c : P}
    (hΔ : poly.IsDeltaMove ℝ i c)
    (ha : poly i ∉ poly.edgeSet ℝ j)
    (hb : poly (finRotate n i) ∉ poly.edgeSet ℝ j)
    {r₀ r₁ s₀ s₁ : ℝ}
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Icc (0 : ℝ) 1)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hπ₀ : projAlong ℝ p₀ d (AffineMap.lineMap (poly i) c r₀) =
      projAlong ℝ p₀ d (poly.edgePath ℝ j s₀))
    (hπ₁ : projAlong ℝ p₀ d (AffineMap.lineMap c (poly (finRotate n i)) r₁) =
      projAlong ℝ p₀ d (poly.edgePath ℝ j s₁)) :
    (∃ k : ℝ, 0 < k ∧ k • d = AffineMap.lineMap (poly i) c r₀ -ᵥ
      poly.edgePath ℝ j s₀) ↔
    (∃ k : ℝ, 0 < k ∧ k • d = AffineMap.lineMap c (poly (finRotate n i)) r₁ -ᵥ
      poly.edgePath ℝ j s₁) := by
  obtain ⟨hd, h₀, h₁, hh₀, hh₁, _, _, hsign⟩ :=
    hΔ.exists_smul_vsub_and_sign_eq ha hb hr₀ hr₁ hs₀ hs₁ hπ₀ hπ₁
  have hpos : 0 < h₀ ↔ 0 < h₁ :=
    ⟨fun h => sign_eq_one_iff.mp (hsign.symm.trans (sign_pos h)),
      fun h => sign_eq_one_iff.mp (hsign.trans (sign_pos h))⟩
  constructor
  · rintro ⟨k, hk, hkx⟩
    have hkeq := smul_left_injective ℝ hd (hkx.trans hh₀.symm)
    exact ⟨h₁, hpos.mp (hkeq ▸ hk), hh₁⟩
  · rintro ⟨k, hk, hky⟩
    have hkeq := smul_left_injective ℝ hd (hky.trans hh₁.symm)
    exact ⟨h₀, hpos.mpr (hkeq ▸ hk), hh₀⟩

end Polygon
