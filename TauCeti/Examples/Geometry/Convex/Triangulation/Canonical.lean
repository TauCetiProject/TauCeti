/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Triangulation.Canonical
import TauCeti.Combinatorics.TopologicalCombinatorics.Enumeration
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Examples: canonical triangulations of dilated simplices

* The canonical triangulation of the second dilate of the triangle with vertices `(0, 0)`,
  `(1, 0)`, `(1, 2)`, which has index `2`, has four facets, all of index `2`
  (`TauCeti.Examples.CanonicalTriangulation.latticeIndex_eq_two_of_mem_facets` and
  `TauCeti.Examples.CanonicalTriangulation.ncard_facets_eq_four`). Their indices add up to
  `8 = 2 ^ 2 * 2`, the normalized area of the dilate.
* The scale has to be positive: at scale `0` the canonical triangulation of a segment is empty,
  while the dilate is a point
  (`TauCeti.Examples.CanonicalTriangulation.space_zero_ne`).
-/

public section

open Finset Submodule
open scoped Pointwise

namespace TauCeti.Examples.CanonicalTriangulation

/-- The vertices `(0, 0)`, `(1, 0)`, `(1, 2)` of a lattice triangle of index `2`. -/
def triangle : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 2]]

/-- The vertices of the triangle are affinely independent. -/
theorem affineIndependent_triangle : AffineIndependent ℝ triangle := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [weightedVSub_eq_linear_combination _ hw] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [triangle, Fin.sum_univ_three] at hw h0 h1
  intro i
  fin_cases i <;> simp <;> linarith

/-- The vertices of the triangle are integer points. -/
theorem triangle_mem (i : Fin 3) :
    triangle i ∈ span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
  rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
  fin_cases i
  · exact ⟨![0, 0], by simp [triangle, funext_iff, Fin.forall_fin_succ]⟩
  · exact ⟨![1, 0], by simp [triangle, funext_iff, Fin.forall_fin_succ]⟩
  · exact ⟨![1, 2], by simp [triangle, funext_iff, Fin.forall_fin_succ]⟩

/-- The triangle has index `2`: its edge lattice consists of the integer vectors with even second
coordinate. -/
theorem latticeIndex_triangle :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).latticeIndex (univ.image triangle) = 2 := by
  have hspan : vectorSpan ℝ (univ.image triangle : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [coe_image, coe_univ, Set.image_univ]
    exact affineIndependent_triangle.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)
  have hedge : AddSubgroup.closure ((Int.castAddHom ℝ).compLeft (Fin 2) ⁻¹'
      ((univ.image triangle : Set (Fin 2 → ℝ)) -ᵥ (univ.image triangle : Set (Fin 2 → ℝ)))) =
      (AddSubgroup.zmultiples (2 : ℤ)).comap (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ℤ) 1) := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) fun z hz ↦ ?_
    · rintro z ⟨p, hp, q, hq, hz⟩
      have h1 := congrFun hz 1
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      have hval (i : Fin 3) : ∃ m : ℤ, triangle i 1 = (m * 2 : ℤ) := by
        fin_cases i
        · exact ⟨0, by simp [triangle]⟩
        · exact ⟨0, by simp [triangle]⟩
        · exact ⟨1, by simp [triangle]⟩
      obtain ⟨a, ha⟩ := hval i
      obtain ⟨b, hb⟩ := hval j
      simp only [vsub_eq_sub, Pi.sub_apply, ha, hb, AddMonoidHom.compLeft_apply,
        Function.comp_apply, Int.coe_castAddHom] at h1
      norm_cast at h1
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨a - b, by simp [← h1, sub_mul]⟩
    · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (AddSubgroup.mem_comap.1 hz)
      have hz' : z = (z 0 - m) • ![1, 0] + m • ![1, 2] := by
        simpa [funext_iff, Fin.forall_fin_succ] using hm.symm
      have hmem (i : Fin 3) : triangle i ∈ (univ.image triangle : Set (Fin 2 → ℝ)) := by simp
      rw [hz']
      refine add_mem (zsmul_mem (AddSubgroup.subset_closure ?_) _)
        (zsmul_mem (AddSubgroup.subset_closure ?_) _)
      · exact ⟨_, hmem 1, _, hmem 0, by simp [triangle, funext_iff, Fin.forall_fin_succ]⟩
      · exact ⟨_, hmem 2, _, hmem 0, by simp [triangle, funext_iff, Fin.forall_fin_succ]⟩
  rw [latticeIndex_span_int_basisFun, hedge, hspan, top_toAddSubgroup, AddSubgroup.comap_top,
    AddSubgroup.relIndex_top_right, AddSubgroup.index_comap_of_surjective _
      (Function.surjective_eval 1), Int.index_zmultiples]
  rfl

/-- The facets of the canonical triangulation of the second dilate of the triangle have the index of
the triangle. -/
theorem latticeIndex_eq_two_of_mem_facets {s : Finset (Fin 2 → ℝ)}
    (hs : s ∈ (affineIndependent_triangle.canonicalTriangulation 2).facets) :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).latticeIndex s = 2 := by
  rw [AffineIndependent.facets_canonicalTriangulation] at hs
  obtain ⟨c, -, rfl⟩ := hs
  rw [latticeIndex_canonicalCell (vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun _ ↦
    sub_mem (triangle_mem _) (triangle_mem _)), latticeIndex_triangle]

/-- The canonical triangulation of the second dilate of the triangle has four facets. -/
theorem ncard_facets_eq_four :
    (affineIndependent_triangle.canonicalTriangulation 2).facets.ncard = 4 :=
  affineIndependent_triangle.ncard_facets_canonicalTriangulation.trans (by norm_num)

/-- At scale `0` the canonical triangulation of the segment from `0` to `1` does not cover the
dilate, which is the point `0`. -/
theorem space_zero_ne (hv : AffineIndependent ℝ ![(0 : ℝ), 1]) :
    (hv.canonicalTriangulation 0).space ≠
      ((0 : ℕ) : ℝ) • convexHull ℝ (Set.range ![(0 : ℝ), 1]) := by
  intro h
  have h0 : (0 : ℝ) ∈ (hv.canonicalTriangulation 0).space := by
    rw [h, Nat.cast_zero, Set.zero_smul_set (convexHull_nonempty_iff.2 (Set.range_nonempty _))]
    exact Set.mem_zero.2 rfl
  obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 h0
  obtain ⟨-, c, hc, -⟩ := hv.mem_faces_canonicalTriangulation.1 hs
  exact card_ne_zero_of_mem hc (TopologicalCombinatorics.card_kuhnCells 1 0)

end TauCeti.Examples.CanonicalTriangulation
