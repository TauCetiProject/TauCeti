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

A graph over one coordinate factor gives a smooth parametrization in a fixed chart whose model
space splits into that factor and a complement. Restriction to a compact domain gives an
embedding. Each graph is centered at the coordinates of its own plaque center.
-/

public section

open Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {U S E H M : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  (c x : M) (e : (U × S) ≃L[ℝ] E) (φ : U → S)

/-- The graph centered at the coordinates of `x` in the extended chart indexed by `c`. -/
@[expose]
noncomputable def graphPlaqueCoord (u : U) : E := extChartAt I c x + e (u, φ u)

/-- The graph parametrized by the inverse extended chart. -/
@[expose]
noncomputable def graphPlaque (u : U) : M := (extChartAt I c).symm (graphPlaqueCoord I c x e φ u)

variable {I c x e φ} {D : Set U}

theorem graphPlaqueCoord_zero (hφ : φ 0 = 0) :
    graphPlaqueCoord I c x e φ 0 = extChartAt I c x := by
  rw [graphPlaqueCoord, hφ, show ((0 : U), (0 : S)) = 0 from rfl, map_zero, add_zero]

/-- A graph through zero parametrizes a plaque through its chosen center in the chart. -/
theorem graphPlaque_zero (hx : x ∈ (extChartAt I c).source) (hφ : φ 0 = 0) :
    graphPlaque I c x e φ 0 = x := by
  rw [graphPlaque, graphPlaqueCoord_zero hφ]
  exact (extChartAt I c).left_inv hx

/-- Applying the fixed chart to the plaque recovers the coordinate graph. -/
theorem graphPlaque_extChartAt (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target)
    {u : U} (hu : u ∈ D) :
    extChartAt I c (graphPlaque I c x e φ u) - extChartAt I c x = e (u, φ u) := by
  rw [graphPlaque, (extChartAt I c).right_inv (hD hu), graphPlaqueCoord, add_sub_cancel_left]

/-- A smooth coordinate graph gives a smooth plaque on its parametrizing domain. -/
theorem contMDiffOn_graphPlaque {n : ℕ∞ω} [IsManifold I n M] (hφ : ContDiffOn ℝ n φ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    ContMDiffOn 𝓘(ℝ, U) I n (graphPlaque I c x e φ) D := by
  have hc : ContDiffOn ℝ n (graphPlaqueCoord I c x e φ) D := by
    unfold graphPlaqueCoord
    exact contDiffOn_const.add (e.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hφ))
  exact (contMDiffOn_extChartAt_symm c).comp hc.contMDiffOn hD

/-- A compact graph parametrization contained in the chart is a closed embedding. -/
theorem isClosedEmbedding_graphPlaque [T2Space M] (hc : IsCompact D)
    (hφ : ContinuousOn φ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    IsClosedEmbedding (fun u : D ↦ graphPlaque I c x e φ u) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have hcont : ContinuousOn (graphPlaqueCoord I c x e φ) D := by
    unfold graphPlaqueCoord
    exact continuousOn_const.add
      (e.continuous.comp_continuousOn (continuousOn_id.prodMk hφ))
  have hplaque : Continuous (fun u : D ↦ graphPlaque I c x e φ u) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm c).comp hcont hD)
  apply hplaque.isClosedEmbedding
  intro u v huv
  apply Subtype.ext
  have he := (graphPlaque_extChartAt hD u.property).symm.trans
    ((congrArg (fun p ↦ extChartAt I c p - extChartAt I c x) huv).trans
      (graphPlaque_extChartAt hD v.property))
  exact congrArg Prod.fst (e.injective he)

/-- The derivative of the centered coordinate graph is the graph of the derivative of its
second coordinate. -/
theorem hasFDerivWithinAt_extChartAt_graphPlaque {u : U} {L : U →L[ℝ] S}
    (hφ : HasFDerivWithinAt φ L D u) (hu : u ∈ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    HasFDerivWithinAt (fun v ↦ extChartAt I c (graphPlaque I c x e φ v) - extChartAt I c x)
      ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod L)) D u := by
  apply ((e : U × S →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt u
    ((hasFDerivWithinAt_id _ _).prodMk hφ)).congr
  · intro v hv
    exact graphPlaque_extChartAt hD hv
  · exact graphPlaque_extChartAt hD hu

/-- The plaque tangent map is the coordinate graph derivative followed by the derivative
of the inverse chart. -/
theorem hasMFDerivWithinAt_graphPlaque [IsManifold I 1 M] {u : U} {L : U →L[ℝ] S}
    (hφ : HasFDerivWithinAt φ L D u) (hu : u ∈ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    HasMFDerivWithinAt 𝓘(ℝ, U) I (graphPlaque I c x e φ) D u
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) (graphPlaqueCoord I c x e φ u)).comp
        ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod L))) := by
  have hc : HasFDerivWithinAt (graphPlaqueCoord I c x e φ)
      ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod L)) D u := by
    unfold graphPlaqueCoord
    exact (((e : U × S →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt u
      ((hasFDerivWithinAt_id _ _).prodMk hφ))).const_add _
  have hd := (mdifferentiableWithinAt_extChartAt_symm (hD hu)).hasMFDerivWithinAt
  exact hd.comp u hc.hasMFDerivWithinAt (fun _ hz ↦ extChartAt_target_subset_range _ (hD hz))

/-- A graph through zero can be restricted to a positive-radius closed ball that lies in
the fixed chart. -/
theorem exists_graphPlaqueCoord_closedBall [I.Boundaryless]
    (hx : x ∈ (extChartAt I c).source) (hφ₀ : φ 0 = 0) (hφ : ContinuousAt φ 0) :
    ∃ r > (0 : ℝ), MapsTo (graphPlaqueCoord I c x e φ) (Metric.closedBall 0 r)
      (extChartAt I c).target := by
  have hc : ContinuousAt (graphPlaqueCoord I c x e φ) 0 := by
    unfold graphPlaqueCoord
    exact continuousAt_const.add (e.continuous.continuousAt.comp (continuousAt_id.prodMk hφ))
  have hmem := extChartAt_target_mem_nhds' ((extChartAt I c).map_source hx)
  rw [← graphPlaqueCoord_zero (e := e) hφ₀] at hmem
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds hmem)
  exact ⟨r/2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr'⟩


/-- At a flat graph's center, its manifold tangent map is the coordinate inclusion
followed by the derivative of the fixed inverse chart at the center's coordinates. -/
theorem hasMFDerivWithinAt_graphPlaque_zero [IsManifold I 1 M]
    (hφ₀ : φ 0 = 0) (hφ : HasFDerivWithinAt φ (0 : U →L[ℝ] S) D 0)
    (hzero : (0 : U) ∈ D)
    (hD : MapsTo (graphPlaqueCoord I c x e φ) D (extChartAt I c).target) :
    HasMFDerivWithinAt 𝓘(ℝ, U) I (graphPlaque I c x e φ) D 0
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) (extChartAt I c x)).comp
        ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S)))) := by
  have h := hasMFDerivWithinAt_graphPlaque hφ hzero hD
  rwa [graphPlaqueCoord_zero hφ₀] at h

end TauCeti
