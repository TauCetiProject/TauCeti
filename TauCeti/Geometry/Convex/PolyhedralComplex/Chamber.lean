/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Convex.PolyhedralComplex.OfPolyhedron
import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
import TauCeti.Geometry.Convex.PolyhedralComplex.Subcomplex

/-!
# Chambers of ambient polyhedral complexes

An ambient finite polyhedral complex has a full-dimensional cell through every
point. Off the walls there is a unique such cell whose interior contains the point. A
preconnected set off the walls stays in one chamber, and a wall has at most one incident
chamber on each side.

The chamber argument adapts `Mei/Geometry/Convex/PolyhedralComplex/Chamber.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.

The local geometry of incident chambers is adapted from
[Mei's chamber incidence construction](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/PolyhedralComplex/Incidence.lean)
(Apache-2.0, copyright 2026 Mei contributors, original author Codex).
-/

public section

open Set Filter Module

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)

/-- A point of a cell's interior cannot belong to another cell of positive
codimension. -/
theorem interior_disjoint_support_codimensionGE_one {P : Set V} (hP : P ∈ C.cells) :
    Disjoint (interior P) (C.codimensionGE 1).support := by
  let := h.finiteDimensional
  refine Set.disjoint_left.mpr fun x hx hxS => ?_
  obtain ⟨Q, hQ, hxQ⟩ := mem_support.mp hxS
  obtain ⟨hQC, hdQ⟩ := mem_cells_codimensionGE.mp hQ
  have hPQ := C.subset_of_mem_intrinsicInterior hP hQC
    (interior_subset_intrinsicInterior hx) hxQ
  have hspan : affineSpan ℝ P = ⊤ := by
    exact top_unique ((isOpen_interior.affineSpan_eq_top ⟨x, hx⟩) ▸
      affineSpan_mono ℝ (interior_subset : interior P ⊆ P))
  have hdle := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hPQ))
  rw [hspan, AffineSubspace.direction_top, finrank_top] at hdle
  omega

/-- A full-dimensional cell has nonempty interior. -/
theorem interior_nonempty_of_mem_cellsOfCodimension_zero {P : Set V}
    (hP : P ∈ C.cellsOfCodimension 0) : (interior P).Nonempty := by
  let := h.finiteDimensional
  obtain ⟨hPC, hdP⟩ := mem_cellsOfCodimension.mp hP
  apply (C.isConvexPolyhedron hPC).convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ((C.nonempty P hPC).mono (subset_affineSpan ℝ P))).mp
  exact Submodule.eq_top_of_finrank_eq (by simpa using hdP)

/-- Off all walls of an ambient complex, a point belongs to the interior of
exactly one full-dimensional cell. -/
theorem exists_unique_mem_interior_of_notMem_walls (hC : C.support = Set.univ) {x : V}
    (hx : ∀ Q ∈ C.walls, x ∉ Q) : ∃! P : Set V, P ∈ C.cellsOfCodimension 0 ∧ x ∈ interior P := by
  let := h.finiteDimensional
  have href : C.IsSubdivision (univ h) := isSubdivision_iff.mpr
    ⟨isWeakRefinement_iff.mpr (fun Q _ => ⟨Set.univ, mem_cells_univ.mpr rfl, subset_univ Q⟩),
      hC.trans support_univ.symm⟩
  have hu : (Set.univ : Set V) ∈ (univ h).cellsOfCodimension 0 := by
    refine mem_cellsOfCodimension.mpr ⟨mem_cells_univ.mpr rfl, ?_⟩
    rw [AffineSubspace.span_univ, AffineSubspace.direction_top, finrank_top, add_zero]
  obtain ⟨P, hP, -, hxP⟩ := href.exists_mem_cellsOfCodimension_subset hu (mem_univ x)
  obtain ⟨hPC, hdP⟩ := mem_cellsOfCodimension.mp hP
  have hxI : x ∈ interior P := by
    by_contra hnot
    have hpoly := C.isConvexPolyhedron hPC
    have hfront : x ∈ intrinsicFrontier ℝ P := by
      rw [← closure_sdiff_intrinsicInterior, hpoly.isClosed.closure_eq]
      refine ⟨hxP, fun hx' => hnot ?_⟩
      have hspanP := hpoly.convex.interior_nonempty_iff_affineSpan_eq_top.mp
        (C.interior_nonempty_of_mem_cellsOfCodimension_zero hP)
      rw [mem_intrinsicInterior_iff_eventually, hspanP] at hx'
      exact mem_interior_iff_mem_nhds.mpr (hx'.2.mono fun y hy => hy (AffineSubspace.mem_top _ _ _))
    obtain ⟨Q, hQP, hxQ, hdQ⟩ := hpoly.exists_facet_of_mem_intrinsicFrontier hfront
    have hQC := C.face_closed P hPC Q ⟨⟨x, hxQ⟩, hQP⟩
    rw [← direction_affineSpan, ← direction_affineSpan] at hdQ
    exact hx Q (mem_cellsOfCodimension.mpr ⟨hQC, by omega⟩) hxQ
  refine ⟨P, ⟨hP, hxI⟩, fun Q hQ => ?_⟩
  exact C.eq_of_mem_intrinsicInterior (mem_cellsOfCodimension.mp hQ.1).1 hPC
    (interior_subset_intrinsicInterior hQ.2) (interior_subset_intrinsicInterior hxI)

/-- A preconnected set off the walls of an ambient complex stays in the chamber it meets. -/
theorem subset_interior_of_isPreconnected_of_avoids_walls (hC : C.support = Set.univ)
    {P S : Set V} (hP : P ∈ C.cellsOfCodimension 0) (hS : IsPreconnected S)
    (havoid : ∀ x ∈ S, ∀ Q ∈ C.walls, x ∉ Q) (hmeet : (S ∩ interior P).Nonempty) :
    S ⊆ interior P := by
  let := h.finiteDimensional
  have ⟨hPC, hdP⟩ := mem_cellsOfCodimension.mp hP
  apply hS.subset_of_closure_inter_subset isOpen_interior hmeet
  rintro x ⟨hxP, hxS⟩
  have hxP' := (closure_minimal interior_subset (C.isConvexPolyhedron hPC).isClosed) hxP
  obtain ⟨Q, ⟨hQ, hxQ⟩, _⟩ :=
    C.exists_unique_mem_interior_of_notMem_walls hC (havoid x hxS)
  have ⟨hQC, hdQ⟩ := mem_cellsOfCodimension.mp hQ
  have he := C.eq_of_subset_of_finrank_direction_le hQC hPC
    (C.subset_of_mem_intrinsicInterior hQC hPC (interior_subset_intrinsicInterior hxQ) hxP')
    (by omega)
  exact he ▸ hxQ

/-- Two full cells containing a wall are equal if their interiors meet the same strict
half-space determined by its affine span. -/
theorem eq_of_wall_subset_of_pos (hC : C.support = Set.univ) {W P Q : Set V}
    (hW : W ∈ C.walls) (hP : P ∈ C.cellsOfCodimension 0) (hQ : Q ∈ C.cellsOfCodimension 0)
    (hWP : W ⊆ P) (hWQ : W ⊆ Q) {p a b : V} (hp : p ∈ W)
    (ha : a ∈ interior P) (hb : b ∈ interior Q) {ν : V →ₗ[ℝ] ℝ}
    (hν : ν.ker = (affineSpan ℝ W).direction) (haν : 0 < ν (a - p))
    (hbν : 0 < ν (b - p)) : P = Q := by
  let := h.finiteDimensional
  let hWC := (mem_cellsOfCodimension.mp hW).1
  let hPC := (mem_cellsOfCodimension.mp hP).1
  let hQC := (mem_cellsOfCodimension.mp hQ).1
  obtain ⟨q, hq⟩ := (C.nonempty W hWC).intrinsicInterior (C.isConvexPolyhedron hWC).convex
  have hqp : ν (q - p) = 0 := by
    rw [← LinearMap.mem_ker, hν]
    exact (affineSpan ℝ W).vsub_mem_direction
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hq)) (subset_affineSpan ℝ _ hp)
  have hshift (z : V) : ν (z - q) = ν (z - p) := by
    rw [map_sub] at hqp
    simp only [map_sub, sub_eq_zero.mp hqp]
  obtain ⟨r, hr, hball, _, _, _⟩ := C.exists_ball_inter_support_codimensionGE_eq hW hq
  obtain ⟨u, hu, hur, huν⟩ :=
    (C.isConvexPolyhedron hPC).convex.exists_mem_interior_ball_of_linearMap_sub_pos
      (hWP (intrinsicInterior_subset hq)) ha (hshift a ▸ haν) hr
  obtain ⟨v, hv, hvr, hvν⟩ :=
    (C.isConvexPolyhedron hQC).convex.exists_mem_interior_ball_of_linearMap_sub_pos
      (hWQ (intrinsicInterior_subset hq)) hb (hshift b ▸ hbν) hr
  let S := Metric.ball q r ∩ {z | ν q < ν z}
  have hS : Convex ℝ S := (convex_ball _ _).inter (convex_halfSpace_gt ν.isLinear _)
  have havoid (z) (hz : z ∈ S) (E) (hE : E ∈ C.walls) (hzE : z ∈ E) : False := by
    have hzW := (hball.subset ⟨hz.1, subset_support
      (C.cellsOfCodimension_subset_cells_codimensionGE 1 hE) hzE⟩).2
    have hdir := (affineSpan ℝ W).vsub_mem_direction (subset_affineSpan ℝ _ hzW)
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hq))
    have hzpos : ν q < ν z := hz.2
    rw [← hν, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hdir
    exact hzpos.ne' hdir
  have hSP := C.subset_interior_of_isPreconnected_of_avoids_walls hC hP hS.isPreconnected havoid
    ⟨u, ⟨hur, (sub_pos.mp ((ν.map_sub u q) ▸ huν))⟩, hu⟩
  exact C.eq_of_mem_intrinsicInterior hPC hQC
    (interior_subset_intrinsicInterior (hSP ⟨hvr, (sub_pos.mp ((ν.map_sub v q) ▸ hvν))⟩))
    (interior_subset_intrinsicInterior hv)

end TauCeti.FinitePolyhedralComplex
