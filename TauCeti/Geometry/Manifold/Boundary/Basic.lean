/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Chart-independent detection of manifold boundary points

This file restates Mathlib's chart-independence results for interior and boundary points against
the range of a model with corners. This is the form used when computing the boundary of a concrete
model.

Mathlib states chart independence for charts of the atlas. The charts produced by local normal
forms, such as the charts of `Manifold.IsImmersionAt`, are only known to lie in the maximal atlas,
so the chart-independence statements here are proved for every chart of
`IsManifold.maximalAtlas`. Membership in the
maximal atlas makes a chart a local diffeomorphism, so Mathlib's
`IsLocalDiffeomorphAt.isInteriorPoint_iff` gives chart independence without a global `IsManifold`
assumption on the charted space.

Under `IsManifold` at nonzero regularity, the preferred extended chart also sends an intrinsic
interior point to coordinates with a neighborhood inside the extended chart target, and its inverse
sends a point of its target to an interior point exactly when that point lies in the interior of
the range of the model.

A `C^k` local diffeomorphism out of a boundaryless source has its image in the manifold interior of
its target when `k ≠ 0` (`IsLocalDiffeomorph.range_subset_interior`).
-/

public section

open Set Topology

open scoped Manifold

namespace TauCeti.ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : WithTop ℕ∞}
  {e e' : OpenPartialHomeomorph M H} {x : M}

/-- Every nonzero-regularity change of charts for a model with corners preserves its intrinsic
interior, in both directions. No boundaryless or finite-dimensional hypothesis is needed. -/
theorem isInteriorPoint_iff_of_mem_contDiffGroupoid {φ : OpenPartialHomeomorph H H}
    (hφ : φ ∈ contDiffGroupoid k I) (hk : k ≠ 0) {z : H} (hz : z ∈ φ.source) :
    I.IsInteriorPoint z ↔ I.IsInteriorPoint (φ z) := by
  let ψ : PartialDiffeomorph I I H H k :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_contDiffGroupoid hφ
      contMDiffOn_invFun := contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid k I).symm hφ) }
  exact (ψ.isLocalDiffeomorphAt I I k hz).isInteriorPoint_iff hk

/-- Every nonzero-regularity change of charts for a model with corners preserves its intrinsic
boundary, in both directions. -/
theorem isBoundaryPoint_iff_of_mem_contDiffGroupoid {φ : OpenPartialHomeomorph H H}
    (hφ : φ ∈ contDiffGroupoid k I) (hk : k ≠ 0) {z : H} (hz : z ∈ φ.source) :
    I.IsBoundaryPoint z ↔ I.IsBoundaryPoint (φ z) := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_of_mem_contDiffGroupoid hφ hk hz]

/-- A preferred chart target is a neighborhood of the coordinates of an intrinsic interior
point at any nonzero manifold regularity. The model may have boundary or corners. -/
theorem extChartAt_target_mem_nhds_of_isInteriorPoint [IsManifold I k M] (hk : k ≠ 0)
    (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) (hi : I.IsInteriorPoint x) :
    (extChartAt I α).target ∈ nhds (extChartAt I α x) := by
  have h := (I.isInteriorPoint_iff_of_mem_atlas hk (chart_mem_atlas H α)
    (by simpa only [extChartAt_source] using hx)).mp hi
  exact mem_interior_iff_mem_nhds.mp h

/-- An interior point of a charted space is detected by any maximal-atlas chart around it,
provided its differentiability exponent is nonzero. -/
theorem isInteriorPoint_iff_mem_interior_range (hk : k ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I k M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ I (e x) ∈ interior (range I) := by
  simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply] using
    (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx).isInteriorPoint_iff hk

/-- The inverse preferred chart at `α` sends a point `z` of its target to an interior point
exactly when `z` lies in the interior of the range of the model, at any nonzero manifold
regularity. -/
theorem isInteriorPoint_extChartAt_symm_iff [IsManifold I k M] (hk : k ≠ 0) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    I.IsInteriorPoint ((extChartAt I α).symm z) ↔ z ∈ interior (range I) := by
  have hsrc : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I α).map_target hz
  rw [isInteriorPoint_iff_mem_interior_range hk (IsManifold.chart_mem_maximalAtlas α) hsrc,
    ← Function.comp_apply (f := I), ← extChartAt_coe, (extChartAt I α).right_inv hz]

/-- For two charts of the maximal atlas with nonzero differentiability exponent around a point
`x`, if the first reads `x` in the interior of its extended target, so does the second. -/
theorem mem_interior_extend_target_of_mem_maximalAtlas (hk : k ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I k M) (he' : e' ∈ IsManifold.maximalAtlas I k M)
    (hex : x ∈ e.source) (hex' : x ∈ e'.source)
    (hx : e.extend I x ∈ interior (e.extend I).target) :
    e'.extend I x ∈ interior (e'.extend I).target := by
  apply e'.mem_interior_extend_target (e'.map_source hex')
  exact (isInteriorPoint_iff_mem_interior_range hk he' hex').1 <|
    (isInteriorPoint_iff_mem_interior_range hk he hex).2
      (e.interior_extend_target_subset_interior_range hx)

/-- A boundary point of a charted space is detected by any maximal-atlas chart around it,
provided its differentiability exponent is nonzero. -/
theorem isBoundaryPoint_iff_mem_frontier_range (hk : k ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I k M) (hx : x ∈ e.source) :
    I.IsBoundaryPoint x ↔ I (e x) ∈ frontier (range I) := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_mem_interior_range hk he hx, I.isClosed_range.frontier_eq]
  simp

end TauCeti.ModelWithCorners

/-- The image of a `C^k` local diffeomorphism out of a boundaryless source is contained in the
manifold interior of its target when `k ≠ 0`. -/
theorem IsLocalDiffeomorph.range_subset_interior
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {k : WithTop ℕ∞} {f : M → N}
    (hf : IsLocalDiffeomorph I J k f) (hk : k ≠ 0) :
    Set.range f ⊆ J.interior N := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ f ⁻¹' J.interior N := by
    rw [hf.preimage_interior hk, ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  exact hx
