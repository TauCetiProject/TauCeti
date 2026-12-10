/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Chamber
public import TauCeti.Geometry.ScatteringDiagram.Path.Complex
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Chambers of an isolated wall crossing

The first wall crossed by an admissible segment is a face of the source chamber. The
corresponding last-wall statement follows by reversing the segment. In particular a segment
with a single crossing determines two incident chambers. For the related local incidence
construction, see
[Mei's chamber incidence construction](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/PolyhedralComplex/Incidence.lean)
(Apache-2.0, copyright 2026 Mei contributors, original author Codex).
-/

public section

open Set TauCeti.WallComplement

namespace TauCeti.WallComplement

/-- Under a functional with positive normal velocity, the value at a crossing lies
strictly between the values at the two endpoints. -/
theorem crossing_value_between_endpoints
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}
    {x y : WallComplement W} {Q : ι} {t : ℝ}
    (ht : (Q, t) ∈ crossings x y) (ν : V →ₗ[ℝ] ℝ) (hv : 0 < ν (y.val - x.val)) :
    ν x.val < ν (AffineMap.lineMap x.val y.val t) ∧
      ν (AffineMap.lineMap x.val y.val t) < ν y.val := by
  have htI := mem_Ioo_of_mem_crossings ht
  have hxy : ν x.val < ν y.val := sub_pos.mp (by simpa only [map_sub] using hv)
  have hvalue : ν (AffineMap.lineMap x.val y.val t) = AffineMap.lineMap (ν x.val) (ν y.val) t :=
    ν.toAffineMap.apply_lineMap _ _ _
  rw [hvalue]
  exact ⟨(left_lt_lineMap_iff_lt htI.1).mpr hxy, (lineMap_lt_right_iff_lt htI.2).mpr hxy⟩

end TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  {x y : WallComplement (fun Q : C.walls => (Q : Set V))}

/-- If there is no earlier crossing, the wall crossed by an admissible segment is contained
in the full cell whose interior contains the source. -/
theorem wall_subset_of_first_crossing (hC : C.support = Set.univ)
    {P : C.cellsOfCodimension 0} (hx : x.val ∈ interior (P : Set V))
    (e : x ⟶ y) {Q : C.walls} {t : ℝ} (ht : (Q, t) ∈ crossings x y)
    (hfirst : ∀ W s, (W, s) ∈ crossings x y → t ≤ s) : (Q : Set V) ⊆ P := by
  let f : ℝ →ᵃ[ℝ] V := AffineMap.lineMap x.val y.val
  have htI := mem_Ioo_of_mem_crossings ht
  have hcov : f '' Ico 0 t ⊆ interior (P : Set V) :=
    C.subset_interior_of_isPreconnected_of_avoids_walls hC P.property
      (isPreconnected_Ico.image f AffineMap.lineMap_continuous.continuousOn)
      (by
        rintro _ ⟨s, hs, rfl⟩ W hW hmem
        exact hs.2.not_ge (hfirst ⟨W, hW⟩ s
          (mem_crossings x y _ s |>.mpr ⟨⟨hs.1, hs.2.le.trans htI.2.le⟩, hmem⟩)))
      ⟨x.val, ⟨0, ⟨le_rfl, htI.1⟩, AffineMap.lineMap_apply_zero _ _⟩, hx⟩
  have hPC := (mem_cellsOfCodimension.mp P.property).1
  have hpP : f t ∈ (P : Set V) := by
    apply closure_minimal (hcov.trans interior_subset) (C.isConvexPolyhedron hPC).isClosed
    apply mem_closure_image AffineMap.lineMap_continuous.continuousAt
    rw [closure_Ico htI.1.ne]
    exact ⟨htI.1.le, le_rfl⟩
  have hpQ := (mem_crossings x y Q t |>.mp ht).2
  have hpI : f t ∈ intrinsicInterior ℝ (Q : Set V) := by
    exact mem_intrinsicInterior_of_notMem_singularSupport hpQ
      (e.down.regular t (Ioo_subset_Icc_self htI))
  exact C.subset_of_mem_intrinsicInterior (mem_cellsOfCodimension.mp Q.property).1 hPC hpI hpP

/-- A segment with exactly one crossing joins chambers containing the crossed wall. -/
theorem wall_subset_of_crossings_eq_singleton (hC : C.support = Set.univ)
    {P P' : C.cellsOfCodimension 0} (hx : x.val ∈ interior (P : Set V))
    (hy : y.val ∈ interior (P' : Set V)) (e : x ⟶ y) {Q : C.walls} {t : ℝ}
    (ht : crossings x y = {(Q, t)}) : (Q : Set V) ⊆ P ∧ (Q : Set V) ⊆ P' := by
  have hQt : (Q, t) ∈ crossings x y := by simp [ht]
  refine ⟨C.wall_subset_of_first_crossing hC hx e hQt ?_,
    C.wall_subset_of_first_crossing hC hy (Quiver.reverse e)
      (mem_crossings_swap_of_mem hQt) ?_⟩
  · intro W s hs
    have he : W = Q ∧ s = t := by simpa [ht] using hs
    exact he.2.ge
  · intro W s hs
    have he : W = Q ∧ 1 - s = t := by
      simpa [ht] using (mem_crossings_swap x y W s).mp hs
    linarith [he.2]

end TauCeti.FinitePolyhedralComplex
