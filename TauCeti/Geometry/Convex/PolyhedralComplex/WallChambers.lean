/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Chamber

/-!
# Chambers along walls of an ambient complex

A connected set off the walls lies in a single chamber. A wall also determines at most one
incident chamber on either prescribed side, independently of the point used to approach the
wall. This makes it possible to attach chamber data to an oriented wall.

The local geometry is adapted from
[Mei's chamber incidence construction](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/PolyhedralComplex/Incidence.lean)
(Apache-2.0, copyright 2026 Mei contributors, original author Codex).
-/

public section

open Set Filter Topology

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)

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

private theorem exists_mem_interior_near_wall {P : Set V} (hP : P ∈ C.cells)
    {p a : V} (hp : p ∈ P) (ha : a ∈ interior P) {ν : V →ₗ[ℝ] ℝ}
    (hν : 0 < ν (a - p)) {r : ℝ} (hr : 0 < r) :
    ∃ b ∈ interior P, b ∈ Metric.ball p r ∧ 0 < ν (b - p) := by
  have hlim : Tendsto (AffineMap.lineMap p a) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using AffineMap.lineMap_continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hball⟩ := (hsmall.and (hlim.eventually (Metric.ball_mem_nhds p hr))).exists
  refine ⟨_, (C.isConvexPolyhedron hP).convex.openSegment_self_interior_subset_interior hp ha
    (lineMap_mem_openSegment ℝ p a ht), hball, ?_⟩
  rw [AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right, map_smul, smul_eq_mul]
  exact mul_pos ht.1 hν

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
  obtain ⟨u, hu, hur, huν⟩ := C.exists_mem_interior_near_wall hPC
    (hWP (intrinsicInterior_subset hq)) ha (hshift a ▸ haν) hr
  obtain ⟨v, hv, hvr, hvν⟩ := C.exists_mem_interior_near_wall hQC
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
