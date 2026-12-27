/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Lipschitz.Curve
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Locally Lipschitz curves for the Riemannian distance

A curve in a manifold is locally Lipschitz in charts
(`TauCeti.Manifold.IsLocallyLipschitzCurveOn`) exactly when it is locally Lipschitz for the distance
of a continuous Riemannian metric. Boundary and corners are allowed.

## Main results

* `TauCeti.Manifold.isLocallyLipschitzCurveOn_iff_locallyLipschitzOn`: on a Riemannian manifold,
  comparison with local Lipschitz continuity for the Riemannian distance.
-/

public section

open Bundle Filter Set
open scoped Manifold NNReal Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ}

/-- **Comparison with the Riemannian distance.** On a manifold whose extended distance is the
Riemannian distance of a continuous Riemannian metric, a curve is locally Lipschitz in charts iff it
is locally Lipschitz for that distance. Boundary and corners are allowed. -/
theorem isLocallyLipschitzCurveOn_iff_locallyLipschitzOn :
    IsLocallyLipschitzCurveOn I γ s ↔ LocallyLipschitzOn s γ := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ isLocallyLipschitzCurveOn_iff.2 fun t ht ↦ ?_⟩
  · obtain ⟨U, hU, K, -, hK⟩ := isLocallyLipschitzCurveOn_iff.1 h t ht
    obtain ⟨W, hW, htW, hle⟩ :=
      exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) (γ t) one_lt_two
    let A := (trivializationAt E (fun w : M ↦ TangentSpace I w) (γ t)).symmL ℝ (γ t)
    have hA := A.lipschitzWith.comp_lipschitzOnWith hK
    refine ⟨2 * (‖A‖₊ * K), U ∩ γ ⁻¹' W,
      inter_mem hU (h.continuousOn t ht (hW.mem_nhds htW)), fun x hx y hy ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hle _ hx.2 _ hy.2).trans (by gcongr; exact hA hx.1 hy.1)
  · obtain ⟨W, hW, htW, C, hC⟩ := exists_open_lipschitzOnWith_extChartAt (I := I) (γ t)
    obtain ⟨K, U, hU, hK⟩ := h ht
    have hsource := h.continuousOn t ht
      (inter_mem (hW.mem_nhds htW) (extChartAt_source_mem_nhds (I := I) (γ t)))
    exact ⟨U ∩ γ ⁻¹' (W ∩ (extChartAt I (γ t)).source), inter_mem hU hsource, C * K,
      fun _ hr ↦ hr.2.2, hC.comp (hK.mono inter_subset_left) fun _ hr ↦ hr.2.1⟩

end TauCeti.Manifold
