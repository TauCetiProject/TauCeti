/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Graph plaques in extended charts

Local stable and unstable manifolds are built as graphs in charts whose model space is aligned
with a tangent splitting. This file packages such a graph as a plaque on the manifold.

A graph `φ : U → S` over one coordinate factor, centered at the coordinates of a point `x` in
the extended chart indexed by `c`, gives the coordinate map `graphPlaqueCoord` into a model space
`E ≃ U × S` and, through the inverse chart, the plaque `graphPlaque`. Each plaque has its own
center, so one chart can parametrize graphs through several points of its source.

## Main results

* `contMDiffOn_graphPlaque`: a smooth graph gives a smooth plaque.
* `isClosedEmbedding_graphPlaque`: a continuous graph on a compact domain whose coordinates stay
  in the chart target gives a closed embedding into a Hausdorff manifold.
* `hasMFDerivWithinAt_graphPlaque`: the plaque tangent map is the derivative of the coordinate
  graph followed by the derivative of the inverse chart.
* `exists_graphPlaqueCoord_closedBall`: on a boundaryless manifold, a graph through zero has its
  coordinates in the chart target on a small closed ball.
-/

public section

open Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 U S E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  (c x : M) (e : (U × S) ≃L[𝕜] E) (φ : U → S)

/-- The graph centered at the coordinates of `x` in the extended chart indexed by `c`. -/
noncomputable def graphPlaqueCoord (u : U) : E := extChartAt I c x + e (u, φ u)

/-- The graph parametrized by the inverse extended chart. -/
noncomputable def graphPlaque (u : U) : M := (extChartAt I c).symm (graphPlaqueCoord I c x e φ u)

/-- The coordinate graph is the chart coordinates of the center plus the graph point. -/
theorem graphPlaqueCoord_apply (u : U) :
    graphPlaqueCoord I c x e φ u = extChartAt I c x + e (u, φ u) := (rfl)

/-- The plaque is the inverse chart applied to the coordinate graph. -/
theorem graphPlaque_apply (u : U) :
    graphPlaque I c x e φ u = (extChartAt I c).symm (graphPlaqueCoord I c x e φ u) := (rfl)

variable {I c x e φ} {D : Set U}

/-- A graph through zero starts at the chart coordinates of its center. -/
@[simp]
theorem graphPlaqueCoord_zero (hφ : φ 0 = 0) :
    graphPlaqueCoord I c x e φ 0 = extChartAt I c x := by
  rw [graphPlaqueCoord_apply, hφ, Prod.mk_zero_zero, map_zero, add_zero]

/-- A graph through zero parametrizes a plaque through its chosen center in the chart. The
source hypothesis is stated for `chartAt`, the simp normal form of the extended chart source. -/
@[simp]
theorem graphPlaque_zero (hx : x ∈ (chartAt H c).source) (hφ : φ 0 = 0) :
    graphPlaque I c x e φ 0 = x := by
  rw [graphPlaque_apply, graphPlaqueCoord_zero hφ]
  exact (extChartAt I c).left_inv (by rwa [extChartAt_source])

/-- The coordinate graph is continuous where its second coordinate is. -/
theorem continuousOn_graphPlaqueCoord (hφ : ContinuousOn φ D) :
    ContinuousOn (graphPlaqueCoord I c x e φ) D :=
  continuousOn_const.add (e.continuous.comp_continuousOn (continuousOn_id.prodMk hφ))

/-- The coordinate graph is continuous at a point where its second coordinate is. -/
theorem continuousAt_graphPlaqueCoord {u : U} (hφ : ContinuousAt φ u) :
    ContinuousAt (graphPlaqueCoord I c x e φ) u :=
  continuousAt_const.add (e.continuous.continuousAt.comp (continuousAt_id.prodMk hφ))

/-- The coordinate graph is as smooth as its second coordinate. -/
theorem contDiffOn_graphPlaqueCoord {n : ℕ∞ω} (hφ : ContDiffOn 𝕜 n φ D) :
    ContDiffOn 𝕜 n (graphPlaqueCoord I c x e φ) D :=
  contDiffOn_const.add (e.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hφ))

/-- The derivative of the coordinate graph is the graph of the derivative of its second
coordinate. -/
theorem hasFDerivWithinAt_graphPlaqueCoord {u : U} {L : U →L[𝕜] S}
    (hφ : HasFDerivWithinAt φ L D u) :
    HasFDerivWithinAt (graphPlaqueCoord I c x e φ)
      ((e : U × S →L[𝕜] E).comp ((ContinuousLinearMap.id 𝕜 U).prod L)) D u :=
  ((e : U × S →L[𝕜] E).hasFDerivAt.comp_hasFDerivWithinAt u
    ((hasFDerivWithinAt_id _ _).prodMk hφ)).const_add _

/-- Applying the fixed chart to the plaque recovers the coordinate graph. -/
theorem extChartAt_graphPlaque (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target)
    {u : U} (hu : u ∈ D) :
    extChartAt I c (graphPlaque I c x e φ u) = graphPlaqueCoord I c x e φ u := by
  rw [graphPlaque_apply, (extChartAt I c).right_inv (hD hu)]

/-- Applying the fixed chart to the plaque and recentring recovers the graph in `U × S`. -/
theorem extChartAt_graphPlaque_sub
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) {u : U} (hu : u ∈ D) :
    extChartAt I c (graphPlaque I c x e φ u) - extChartAt I c x = e (u, φ u) := by
  rw [extChartAt_graphPlaque hD hu, graphPlaqueCoord_apply, add_sub_cancel_left]

/-- A smooth coordinate graph gives a smooth plaque on its parametrizing domain. -/
theorem contMDiffOn_graphPlaque {n : ℕ∞ω} [IsManifold I n M] (hφ : ContDiffOn 𝕜 n φ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    ContMDiffOn 𝓘(𝕜, U) I n (graphPlaque I c x e φ) D :=
  (contMDiffOn_extChartAt_symm c).comp (contDiffOn_graphPlaqueCoord hφ).contMDiffOn hD

/-- A continuous graph whose coordinates stay in the chart target gives a continuous plaque. -/
theorem continuousOn_graphPlaque (hφ : ContinuousOn φ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    ContinuousOn (graphPlaque I c x e φ) D :=
  (continuousOn_extChartAt_symm c).comp (continuousOn_graphPlaqueCoord hφ) hD

/-- A plaque is injective on a domain whose coordinates stay in the chart target. -/
theorem injOn_graphPlaque (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    InjOn (graphPlaque I c x e φ) D := by
  intro u hu v hv huv
  have he := (extChartAt_graphPlaque_sub hD hu).symm.trans
    ((congrArg (fun p ↦ extChartAt I c p - extChartAt I c x) huv).trans
      (extChartAt_graphPlaque_sub hD hv))
  exact congrArg Prod.fst (e.injective he)

/-- A compact graph parametrization contained in the chart is a closed embedding. -/
theorem isClosedEmbedding_graphPlaque [T2Space M] (hc : IsCompact D)
    (hφ : ContinuousOn φ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    IsClosedEmbedding (fun u : D ↦ graphPlaque I c x e φ u) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  apply (continuousOn_iff_continuous_domRestrict.mp (continuousOn_graphPlaque hφ hD))
    |>.isClosedEmbedding
  intro u v huv
  exact Subtype.ext (injOn_graphPlaque hD u.property v.property huv)

/-- The derivative of the centered coordinate graph is the graph of the derivative of its
second coordinate. -/
theorem hasFDerivWithinAt_extChartAt_graphPlaque_sub {u : U} {L : U →L[𝕜] S}
    (hφ : HasFDerivWithinAt φ L D u) (hu : u ∈ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    HasFDerivWithinAt (fun v ↦ extChartAt I c (graphPlaque I c x e φ v) - extChartAt I c x)
      ((e : U × S →L[𝕜] E).comp ((ContinuousLinearMap.id 𝕜 U).prod L)) D u :=
  ((hasFDerivWithinAt_graphPlaqueCoord hφ).sub_const _).congr
    (fun _ hv ↦ by rw [extChartAt_graphPlaque hD hv]) (by rw [extChartAt_graphPlaque hD hu])

/-- The plaque tangent map is the coordinate graph derivative followed by the derivative
of the inverse chart. -/
theorem hasMFDerivWithinAt_graphPlaque [IsManifold I 1 M] {u : U} {L : U →L[𝕜] S}
    (hφ : HasFDerivWithinAt φ L D u) (hu : u ∈ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    HasMFDerivWithinAt 𝓘(𝕜, U) I (graphPlaque I c x e φ) D u
      ((mfderivWithin 𝓘(𝕜, E) I (extChartAt I c).symm (range I) (graphPlaqueCoord I c x e φ u)).comp
        ((e : U × S →L[𝕜] E).comp ((ContinuousLinearMap.id 𝕜 U).prod L))) :=
  (mdifferentiableWithinAt_extChartAt_symm (hD hu)).hasMFDerivWithinAt.comp u
    (hasFDerivWithinAt_graphPlaqueCoord hφ).hasMFDerivWithinAt
    (fun _ hz ↦ extChartAt_target_subset_range _ (hD hz))

/-- A graph through zero can be restricted to a positive-radius closed ball that lies in
the fixed chart. -/
theorem exists_graphPlaqueCoord_closedBall [I.Boundaryless]
    (hx : x ∈ (extChartAt I c).source) (hφ₀ : φ 0 = 0) (hφ : ContinuousAt φ 0) :
    ∃ r > (0 : ℝ), MapsTo (graphPlaqueCoord I c x e φ) (Metric.closedBall 0 r)
      (extChartAt I c).target := by
  have hmem := extChartAt_target_mem_nhds' ((extChartAt I c).map_source hx)
  rw [← graphPlaqueCoord_zero (e := e) hφ₀] at hmem
  obtain ⟨r, hr, hr'⟩ :=
    Metric.mem_nhds_iff.mp ((continuousAt_graphPlaqueCoord hφ).preimage_mem_nhds hmem)
  exact ⟨r/2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr'⟩

end TauCeti
