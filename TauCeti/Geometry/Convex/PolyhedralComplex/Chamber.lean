/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Geometry.Convex.PolyhedralComplex.OfPolyhedron
import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
import TauCeti.Geometry.Convex.PolyhedralComplex.Subcomplex

/-!
# Chambers of ambient polyhedral complexes

If a rational-normal polyhedron is a union of cells of a finite polyhedral
complex, cells of its own dimension already cover it. An ambient complex thus
has a full-dimensional cell through every point. Off the walls there is a
unique such cell whose interior contains the point.

The chamber argument adapts `Mei/Geometry/Convex/PolyhedralComplex/Chamber.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
-/

public section

open Set Filter Module

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)

/-- If a rational-normal polyhedron is a union of cells of a complex, the cells
with its full affine span already cover it. -/
theorem exists_mem_cells_subset_affineSpan_eq_of_cover {P : Set V}
    (hP : IsRationalNormalPolyhedron h P)
    (hcover : ∀ x ∈ P, ∃ Q ∈ C.cells, x ∈ Q ∧ Q ⊆ P) {x : V} (hx : x ∈ P) :
    ∃ Q ∈ C.cells, Q ⊆ P ∧ x ∈ Q ∧ affineSpan ℝ Q = affineSpan ℝ P := by
  let F := C.generatedSubcomplex {Q | Q ⊆ P}
  have hs : F.support = P := by
    rw [support_generatedSubcomplex]
    ext y
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hQ, hyQ⟩ => hQ hyQ,
      fun hy => by
        obtain ⟨Q, hQC, hyQ, hQP⟩ := hcover y hy
        exact ⟨Q, hQC, hQP, hyQ⟩⟩
  have href := (F.isSubdivision_ofPolyhedron hP).mpr hs
  obtain ⟨Q, hQ, hQP, hxQ, hspan⟩ :=
    href.exists_mem_cells_subset_affineSpan_eq (self_mem_cells_ofPolyhedron hP ⟨x, hx⟩) hx
  exact ⟨Q, (mem_cells_generatedSubcomplex.mp hQ).1, hQP, hxQ, hspan⟩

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

end TauCeti.FinitePolyhedralComplex
