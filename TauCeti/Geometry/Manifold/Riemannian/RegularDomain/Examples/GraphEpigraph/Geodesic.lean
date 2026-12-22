/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.GraphEpigraph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic.Basic

/-!
# Geodesics of the region above a graph are straight segments

Let `w : ℝ → ℝ` be smooth and let `{y ≥ w(x)}` be the region above its graph with the metric pulled
back along its inclusion `j` into the flat plane (`TauCeti.graphEpigraphRiemannianBundle`). The
geodesics of the plane are the affine lines, so on a preconnected parameter set `s` with unique
derivatives containing `0`, a curve `γ` in `{y ≥ w(x)}` is a geodesic with initial data `(p, v)`
exactly when `j (γ t) = p + t • dj v` for `t ∈ s`
(`TauCeti.isGeodesicCurveOnFrom_graphEpigraph_iff`).
-/

public section

open Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Geodesics of the region above a graph.** On a preconnected parameter set `s` with unique
derivatives containing `0`, a curve `γ` in `{y ≥ w(x)}`, with the flat metric, is a geodesic with
initial data `(p, v)` exactly when `j (γ t) = p + t • dj v` for every `t ∈ s`. -/
theorem isGeodesicCurveOnFrom_graphEpigraph_iff (hw : ContDiff ℝ ∞ w) {γ : ℝ → graphEpigraph w}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hs' : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    {p : graphEpigraph w}
    {v : letI := graphEpigraphChartedSpace hw; TangentSpace (𝓡∂ (1 + 1)) p} :
    letI := graphEpigraphChartedSpace hw
    haveI := isManifold_graphEpigraph hw
    letI := graphEpigraphRiemannianBundle hw
    Manifold.IsGeodesicCurveOnFrom (𝓡∂ (1 + 1)) γ s p v ↔
      EqOn (fun t ↦ (γ t : ℝ²))
        (fun t ↦ (p : ℝ²) + t • NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : ℝ²)
          (mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ²) (Subtype.val : graphEpigraph w → ℝ²) p v)) s :=
  (isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff (contMDiff_graphSub hw)
    (isRegularValue_graphSub (hw.differentiable (by simp)) 0)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm.trans
      (Manifold.isGeodesicCurveOnFrom_iff_eqOn_add_smul hs hs' h0)

end TauCeti
