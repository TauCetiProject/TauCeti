/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Chamber
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.LinearAlgebra.AffineSpace.Ordered
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Chambers of an isolated wall crossing

The first wall crossed in its relative interior is a face of the source chamber. The
corresponding last-wall statement follows by reversing the segment. In particular a segment
with a single crossing determines the incident chambers on each side. For the related local
incidence construction, see
[Mei's chamber incidence construction](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/PolyhedralComplex/Incidence.lean)
(Apache-2.0, copyright 2026 Mei contributors, original author Codex).
-/

public section

open Set TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  {x y : WallComplement (fun Q : C.walls => (Q : Set V))}

/-- If there is no earlier crossing, the wall crossed in its relative interior is contained
in the full cell whose interior contains the source. -/
theorem wall_subset_of_first_crossing
    {P : C.cellsOfCodimension 0} (hx : x.val ∈ interior (P : Set V))
    {Q : C.walls} {t : ℝ} (ht : (Q, t) ∈ crossings x y)
    (hpI : AffineMap.lineMap x.val y.val t ∈ intrinsicInterior ℝ (Q : Set V))
    (hfirst : ∀ W s, (W, s) ∈ crossings x y → t ≤ s) : (Q : Set V) ⊆ P := by
  let f : ℝ →ᵃ[ℝ] V := AffineMap.lineMap x.val y.val
  have htI := mem_Ioo_of_mem_crossings ht
  have hcov : f '' Ico 0 t ⊆ interior (P : Set V) :=
    C.subset_interior_of_isPreconnected_of_forall_notMem_walls P.property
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
  exact C.subset_of_mem_intrinsicInterior (mem_cellsOfCodimension.mp Q.property).1 hPC hpI hpP

/-- A segment with exactly one crossing joins chambers containing the crossed wall. -/
theorem wall_subset_of_crossings_eq_singleton
    {P P' : C.cellsOfCodimension 0} (hx : x.val ∈ interior (P : Set V))
    (hy : y.val ∈ interior (P' : Set V)) (e : x ⟶ y) {Q : C.walls} {t : ℝ}
    (ht : crossings x y = {(Q, t)}) : (Q : Set V) ⊆ P ∧ (Q : Set V) ⊆ P' := by
  have hQt : (Q, t) ∈ crossings x y := by simp [ht]
  have hrev := mem_crossings_swap_of_mem hQt
  have hp := mem_intrinsicInterior_of_notMem_singularSupport ((mem_crossings x y Q t).mp hQt).2
    (e.down.regular t (mem_crossings x y Q t |>.mp hQt).1)
  have hp' : AffineMap.lineMap y.val x.val (1 - t) ∈ intrinsicInterior ℝ (Q : Set V) := by
    rwa [AffineMap.lineMap_apply_one_sub]
  refine ⟨C.wall_subset_of_first_crossing hx hQt hp ?_,
    C.wall_subset_of_first_crossing hy hrev hp' ?_⟩
  · intro W s hs
    have he : W = Q ∧ s = t := by simpa [ht] using hs
    exact he.2.ge
  · intro W s hs
    have he : W = Q ∧ 1 - s = t := by
      simpa [ht] using (mem_crossings_swap x y W s).mp hs
    linarith [he.2]

/-- Two positive single crossings of the same wall join the same chambers in the same order. -/
theorem chambers_eq_of_positive_single_crossings_same_wall
    {x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    {P R P' R' : C.cellsOfCodimension 0}
    (hx : x.val ∈ interior (P : Set V)) (hy : y.val ∈ interior (R : Set V))
    (hx' : x'.val ∈ interior (P' : Set V)) (hy' : y'.val ∈ interior (R' : Set V))
    (e : x ⟶ y) (e' : x' ⟶ y') {Q : C.walls} {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : (affineSpan ℝ (Q : Set V)).direction ≤ ν.ker)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    P = P' ∧ R = R' := by
  have ⟨hxs, hys⟩ := C.wall_subset_of_crossings_eq_singleton hx hy e ht
  have ⟨hxs', hys'⟩ := C.wall_subset_of_crossings_eq_singleton hx' hy' e' ht'
  have hc : (Q, t) ∈ crossings x y := by simp [ht]
  have hc' : (Q, t') ∈ crossings x' y' := by simp [ht']
  have hp := (mem_crossings x y Q t).mp hc |>.2
  have hq := (mem_crossings x' y' Q t').mp hc' |>.2
  have hpq := ν.apply_eq_of_direction_le_ker hν hp hq
  have hv₁ : ν x.val < ν y.val := sub_pos.mp (by simpa only [map_sub] using hv)
  have hv₂ : ν x'.val < ν y'.val := sub_pos.mp (by simpa only [map_sub] using hv')
  have ⟨hneg, hpos⟩ : ν (AffineMap.lineMap x.val y.val t) ∈ Ioo (ν x.val) (ν y.val) := by
    simpa only [LinearMap.coe_toAffineMap] using
      ν.toAffineMap.apply_lineMap_mem_Ioo (mem_Ioo_of_mem_crossings hc) hv₁
  have ⟨hneg', hpos'⟩ : ν (AffineMap.lineMap x'.val y'.val t') ∈ Ioo (ν x'.val) (ν y'.val) := by
    simpa only [LinearMap.coe_toAffineMap] using
      ν.toAffineMap.apply_lineMap_mem_Ioo (mem_Ioo_of_mem_crossings hc') hv₂
  have hν' : (affineSpan ℝ (Q : Set V)).direction ≤ (-ν).ker := by
    rwa [LinearMap.ker_neg]
  refine ⟨Subtype.ext (C.eq_of_wall_subset_of_pos Q.property P.property P'.property
    hxs hxs' hp hx hx' hν' ?_ ?_),
    Subtype.ext (C.eq_of_wall_subset_of_pos Q.property R.property R'.property
      hys hys' hp hy hy' hν ?_ ?_)⟩
  all_goals simp only [LinearMap.neg_apply, map_sub]; linarith

end TauCeti.FinitePolyhedralComplex
