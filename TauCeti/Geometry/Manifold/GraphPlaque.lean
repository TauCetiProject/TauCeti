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

A graph over one coordinate factor gives a smooth parametrization in a chart whose model
space splits into that factor and a complement. Restriction to a compact domain gives an
embedding. The centered coordinates compute the tangent map at the origin.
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
  (x : M) (e : (U × S) ≃L[ℝ] E) (φ : U → S)

/-- The graph in extended coordinates centered at the chart point. -/
@[expose]
noncomputable def graphPlaqueCoord (u : U) : E := extChartAt I x x + e (u, φ u)

/-- The graph parametrized by the inverse extended chart. -/
@[expose]
noncomputable def graphPlaque (u : U) : M := (extChartAt I x).symm (graphPlaqueCoord I x e φ u)

variable {I x e φ} {D : Set U}

/-- A graph through zero parametrizes a plaque through the center of its chart. -/
theorem graphPlaque_zero (hφ : φ 0 = 0) : graphPlaque I x e φ 0 = x := by
  rw [graphPlaque, graphPlaqueCoord, hφ, show ((0 : U), (0 : S)) = 0 from rfl, map_zero, add_zero]
  exact (extChartAt I x).left_inv (mem_extChartAt_source x)

/-- Applying the centered chart to the plaque recovers the coordinate graph. -/
theorem graphPlaque_extChartAt (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target)
    {u : U} (hu : u ∈ D) :
    extChartAt I x (graphPlaque I x e φ u) - extChartAt I x x = e (u, φ u) := by
  rw [graphPlaque, (extChartAt I x).right_inv (hD hu), graphPlaqueCoord, add_sub_cancel_left]

/-- A smooth coordinate graph gives a smooth plaque on its parametrizing domain. -/
theorem contMDiffOn_graphPlaque {n : ℕ∞ω} [IsManifold I n M] (hφ : ContDiffOn ℝ n φ D)
    (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target) :
    ContMDiffOn 𝓘(ℝ, U) I n (graphPlaque I x e φ) D := by
  have hc : ContDiffOn ℝ n (graphPlaqueCoord I x e φ) D := by
    unfold graphPlaqueCoord
    exact contDiffOn_const.add (e.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hφ))
  exact (contMDiffOn_extChartAt_symm x).comp hc.contMDiffOn hD

/-- A compact graph parametrization contained in the chart is a closed embedding. -/
theorem isClosedEmbedding_graphPlaque [T2Space M] (hc : IsCompact D)
    (hφ : ContinuousOn φ D)
    (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target) :
    IsClosedEmbedding (fun u : D ↦ graphPlaque I x e φ u) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have hcont : ContinuousOn (graphPlaqueCoord I x e φ) D := by
    unfold graphPlaqueCoord
    exact continuousOn_const.add
      (e.continuous.comp_continuousOn (continuousOn_id.prodMk hφ))
  have hplaque : Continuous (fun u : D ↦ graphPlaque I x e φ u) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm x).comp hcont hD)
  apply hplaque.isClosedEmbedding
  intro u v huv
  apply Subtype.ext
  have he := (graphPlaque_extChartAt hD u.property).symm.trans
    ((congrArg (fun p ↦ extChartAt I x p - extChartAt I x x) huv).trans
      (graphPlaque_extChartAt hD v.property))
  exact congrArg Prod.fst (e.injective he)

/-- The derivative of the centered coordinate graph is the graph of the derivative of its
second coordinate. -/
theorem hasFDerivWithinAt_extChartAt_graphPlaque {u : U} {L : U →L[ℝ] S}
    (hφ : HasFDerivWithinAt φ L D u) (hu : u ∈ D)
    (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target) :
    HasFDerivWithinAt (fun v ↦ extChartAt I x (graphPlaque I x e φ v) - extChartAt I x x)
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
    (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target) :
    HasMFDerivWithinAt 𝓘(ℝ, U) I (graphPlaque I x e φ) D u
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (graphPlaqueCoord I x e φ u)).comp
        ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod L))) := by
  have hc : HasFDerivWithinAt (graphPlaqueCoord I x e φ)
      ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod L)) D u := by
    unfold graphPlaqueCoord
    exact (((e : U × S →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt u
      ((hasFDerivWithinAt_id _ _).prodMk hφ))).const_add _
  have hd := (mdifferentiableWithinAt_extChartAt_symm (hD hu)).hasMFDerivWithinAt
  exact hd.comp u hc.hasMFDerivWithinAt (fun _ hz ↦ extChartAt_target_subset_range _ (hD hz))


/-- The derivative of an extended chart at its center, with the inverse given by the
within-range derivative of the inverse chart. -/
noncomputable def extChartAtTangentEquiv (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (x : M) : TangentSpace I x ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x)
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x x))
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (mem_extChartAt_source x))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (mem_extChartAt_source x))

/-- The coordinate change can be chosen so that the inverse chart has any prescribed
continuous linear identification of the split coordinates with the tangent space at its center. -/
theorem exists_graphPlaqueCoord_alignment [IsManifold I 1 M]
    (A : (U × S) ≃L[ℝ] TangentSpace I x) :
    ∃ e : (U × S) ≃L[ℝ] E, ∀ z : U × S,
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x x) (e z) = A z := by
  refine ⟨A.trans (extChartAtTangentEquiv I x), fun z ↦ ?_⟩
  exact (extChartAtTangentEquiv I x).symm_apply_apply (A z)

/-- A graph through zero can be restricted to a positive-radius closed ball that lies in
the centered chart. -/
theorem exists_graphPlaqueCoord_closedBall [I.Boundaryless]
    (hφ₀ : φ 0 = 0) (hφ : ContinuousAt φ 0) :
    ∃ r > (0 : ℝ), MapsTo (graphPlaqueCoord I x e φ) (Metric.closedBall 0 r)
      (extChartAt I x).target := by
  have hc : ContinuousAt (graphPlaqueCoord I x e φ) 0 := by
    unfold graphPlaqueCoord
    exact continuousAt_const.add (e.continuous.continuousAt.comp (continuousAt_id.prodMk hφ))
  have hzero : graphPlaqueCoord I x e φ 0 = extChartAt I x x := by
    rw [graphPlaqueCoord, hφ₀, show ((0 : U), (0 : S)) = 0 from rfl, map_zero, add_zero]
  have hmem := extChartAt_target_mem_nhds (I := I) x
  rw [← hzero] at hmem
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds hmem)
  exact ⟨r/2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr'⟩


/-- A flat graph at the origin has the prescribed tangent inclusion in an aligned chart. -/
theorem hasMFDerivWithinAt_graphPlaque_zero_of_alignment [IsManifold I 1 M]
    (A : (U × S) ≃L[ℝ] TangentSpace I x) (hφ₀ : φ 0 = 0)
    (hφ : HasFDerivWithinAt φ (0 : U →L[ℝ] S) D 0)
    (hzero : (0 : U) ∈ D)
    (hD : MapsTo (graphPlaqueCoord I x e φ) D (extChartAt I x).target)
    (halign : ∀ z : U × S,
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x x) (e z) = A z) :
    HasMFDerivWithinAt 𝓘(ℝ, U) I (graphPlaque I x e φ) D 0
      ((A : U × S →L[ℝ] TangentSpace I x).comp
        ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S))) := by
  have hc : graphPlaqueCoord I x e φ 0 = extChartAt I x x := by
    rw [graphPlaqueCoord, hφ₀, show ((0 : U), (0 : S)) = 0 from rfl, map_zero, add_zero]
  have h := hasMFDerivWithinAt_graphPlaque hφ hzero hD
  rw [hc] at h
  have he : (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm
      (range I) (extChartAt I x x)).comp
        ((e : U × S →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S))) =
      (A : U × S →L[ℝ] TangentSpace I x).comp
        ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S)) := by
    apply ContinuousLinearMap.ext
    intro z
    exact halign (z, 0)
  exact he ▸ h

end TauCeti
