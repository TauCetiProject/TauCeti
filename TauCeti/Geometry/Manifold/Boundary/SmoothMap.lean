/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Derivative

/-!
# Smooth maps with values in the intrinsic boundary

A map to the actual boundary manifold is smooth exactly when its composite with the boundary
inclusion is smooth. This holds even before proving smooth compatibility of the ambient atlas:
`TauCeti.boundaryParam_extChartAt` identifies the inclusion with insertion of a zero coordinate
in preferred charts. The same holds for differentiability at a point
(`TauCeti.mdifferentiableAt_iff_comp_subtypeVal_boundary`). Conversely, a smooth map on the ambient
manifold restricts to a smooth map on the boundary manifold (`ContMDiff.comp_subtypeVal_boundary`),
and a proper map on it restricts to a proper map on the closed boundary
(`IsProperMap.comp_subtypeVal_boundary`). A map of boundaries which agrees near a point with a map
of the ambient manifolds differentiable there is differentiable there
(`MDifferentiableAt.boundary_of_eventually_coe_eq`).
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {k : ℕ∞ω}
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The boundary inclusion is smooth in the induced charts, without any condition on
transitions between distinct ambient charts. -/
theorem contMDiff_subtypeVal_boundary :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) := by
  intro p
  refine contMDiffAt_iff_target.mpr ⟨continuous_subtypeVal.continuousAt, ?_⟩
  refine ((euclideanHalfSpaceBoundaryParam n).contMDiff.contMDiffAt.comp p
    (contMDiffAt_extChartAt (I := 𝓡 n))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) p] with q hq
  exact (boundaryParam_extChartAt hq).symm

/-- A map to the induced boundary manifold is smooth within a set precisely when its ambient
inclusion is smooth within that set. The evaluation point need not belong to the set. -/
theorem contMDiffWithinAt_iff_comp_subtypeVal_boundary
    {f : X → (𝓡∂ (n + 1)).boundary M} {s : Set X} {x : X} :
    ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k f s x ↔
      ContMDiffWithinAt I (𝓡∂ (n + 1)) k (Subtype.val ∘ f) s x := by
  refine ⟨fun hf ↦ contMDiff_subtypeVal_boundary.contMDiffAt.comp_contMDiffWithinAt x hf,
    fun hf ↦ ?_⟩
  obtain ⟨hc, hd⟩ := contMDiffWithinAt_iff_target.mp hf
  refine contMDiffWithinAt_iff_target.mpr
    ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hc, ?_⟩
  exact ((euclideanHalfSpaceBoundaryProj n).contMDiff.contMDiffAt.comp_contMDiffWithinAt x hd).congr
    (fun y _ ↦ (boundaryProj_extChartAt (f x) (f y)).symm)
    (boundaryProj_extChartAt (f x) (f x)).symm

/-- Smoothness of a map into the intrinsic boundary can be checked after ambient inclusion. -/
theorem contMDiff_iff_comp_subtypeVal_boundary
    {f : X → (𝓡∂ (n + 1)).boundary M} :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k f ↔
      ContMDiff I (𝓡∂ (n + 1)) k (Subtype.val ∘ f) := by
  simp only [ContMDiff, ← contMDiffWithinAt_univ,
    contMDiffWithinAt_iff_comp_subtypeVal_boundary]

/-- A map to the induced boundary manifold is differentiable at a point precisely when its ambient
inclusion is differentiable there. -/
theorem mdifferentiableAt_iff_comp_subtypeVal_boundary
    {f : X → (𝓡∂ (n + 1)).boundary M} {x : X} :
    MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ↔
      MDifferentiableAt I (𝓡∂ (n + 1)) (Subtype.val ∘ f) x := by
  refine ⟨fun hf ↦
    ((contMDiff_subtypeVal_boundary (k := 1)).mdifferentiableAt one_ne_zero).comp x hf,
    fun hf ↦ ?_⟩
  obtain ⟨hc, hd⟩ := mdifferentiableAt_iff_target.1 hf
  refine mdifferentiableAt_iff_target.2 ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc, ?_⟩
  -- A chart of the boundary is the ambient chart followed by the projection.
  exact ((euclideanHalfSpaceBoundaryProj n).mdifferentiableAt.comp x hd).congr_of_eventuallyEq
    (.of_forall fun y ↦ (boundaryProj_extChartAt (f x) (f y)).symm)

/-- A map `g : ∂M → ∂M'` which agrees near `q` with a map `f : M → M'` differentiable at `q` is
differentiable at `q`. The dimensions of `M` and `M'` may differ. -/
theorem _root_.MDifferentiableAt.boundary_of_eventually_coe_eq {m : ℕ} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m + 1)) M'] {f : M → M'}
    {q : (𝓡∂ (n + 1)).boundary M} {g : (𝓡∂ (n + 1)).boundary M → (𝓡∂ (m + 1)).boundary M'}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (m + 1)) f q) (h : ∀ᶠ p in 𝓝 q, (g p : M') = f p) :
    MDifferentiableAt (𝓡 n) (𝓡 m) g q :=
  mdifferentiableAt_iff_comp_subtypeVal_boundary.2 <|
    (hf.comp q ((contMDiff_subtypeVal_boundary (k := 1)).mdifferentiableAt
      one_ne_zero)).congr_of_eventuallyEq h

/-- The restriction of a smooth map to the boundary manifold is smooth. -/
theorem _root_.ContMDiff.comp_subtypeVal_boundary {F : M → X}
    (hF : ContMDiff (𝓡∂ (n + 1)) I k F) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I k
      (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) :=
  hF.comp TauCeti.contMDiff_subtypeVal_boundary

/-- The restriction of a proper map to the boundary manifold is proper, since the boundary is
closed. -/
theorem _root_.IsProperMap.comp_subtypeVal_boundary {Y : Type*} [TopologicalSpace Y] {F : M → Y}
    (hF : IsProperMap F) :
    IsProperMap (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) :=
  hF.restrict ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M)

end TauCeti
