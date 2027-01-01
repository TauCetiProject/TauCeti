/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Local finiteness of Hausdorff measure under a map with a Lipschitz local inverse

Let `f : X → Y` have near `x` a left inverse `g` that is Lipschitz on a set `t` into which `f` maps
a neighbourhood of `x`. For a local diffeomorphism `t` is a neighbourhood of `f x`; in a chart of a
manifold with boundary it is one only relative to the range of the chart. Then the points of
`f⁻¹(Z)` near `x` are images under `g` of points of `Z ∩ t`, and a Lipschitz map does not increase
the `d`-dimensional Hausdorff measure by more than a constant factor. So if `μH[d] (Z ∩ t)` is
finite, `f⁻¹(Z)` has finite `μH[d]` near `x`: local finiteness of the Hausdorff measure of a set can
be read in any bi-Lipschitz coordinates. No measurability of `Z` is needed.

## Main results

* `LipschitzOnWith.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`: the preimage of a set of
  finite Hausdorff measure under a map with a Lipschitz local left inverse has finite Hausdorff
  measure near the point.
* `ContinuousLinearEquiv.exists_pos_mapsTo_ball_and_hausdorffMeasure_preimage_inter_ne_top`: the
  same on a ball, for an affine isomorphism `x ↦ p + Φ x` of normed spaces.
-/

public section

open Filter MeasureTheory Metric Set
open scoped MeasureTheory NNReal Topology

/-- **Hausdorff measure of a preimage under a map with a Lipschitz local inverse.** Let `f` map a
neighbourhood of `x` into `t`, and let `g`, Lipschitz on `t`, be a left inverse of `f` near `x`. If
`Z ∩ t` has finite `d`-dimensional Hausdorff measure, `d ≥ 0`, then so does the part of `f⁻¹(Z)` in
some neighbourhood of `x`. -/
theorem LipschitzOnWith.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {g : Y → X} {x : X} {t Z : Set Y} {d : ℝ}
    (hg : LipschitzOnWith K g t) (ht : f ⁻¹' t ∈ 𝓝 x)
    (hgf : ∀ᶠ x' in 𝓝 x, g (f x') = x') (hd : 0 ≤ d) (hZ : μH[d] (Z ∩ t) ≠ ⊤) :
    ∃ U ∈ 𝓝 x, μH[d] (f ⁻¹' Z ∩ U) ≠ ⊤ := by
  refine ⟨_, inter_mem ht hgf, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top) hZ)
    ((measure_mono fun x' hx' ↦ ?_).trans
      ((hg.mono inter_subset_right).hausdorffMeasure_image_le hd))⟩
  exact ⟨f x', ⟨hx'.1, hx'.2.1⟩, hx'.2.2⟩

/-- **Hausdorff measure of a preimage in affine coordinates.** Let `Φ : F → E` be a continuous
linear isomorphism of normed spaces, and let `Z ⊆ E` have finite `d`-dimensional Hausdorff measure,
`d ≥ 0`, in the ball of radius `r > 0` about `p`. Then the affine chart `x ↦ p + Φ x` maps some ball
about `0` into that ball, and the preimage of `Z` has finite `d`-dimensional Hausdorff measure in
it. -/
theorem ContinuousLinearEquiv.exists_pos_mapsTo_ball_and_hausdorffMeasure_preimage_inter_ne_top
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace F] [BorelSpace F] (Φ : F ≃L[𝕜] E) {p : E} {Z : Set E} {r d : ℝ} (hr : 0 < r)
    (hd : 0 ≤ d) (hZ : μH[d] (Z ∩ ball p r) ≠ ⊤) :
    ∃ r' > 0, MapsTo (fun x ↦ p + Φ x) (ball 0 r') (ball p r) ∧
      μH[d] ((fun x ↦ p + Φ x) ⁻¹' Z ∩ ball 0 r') ≠ ⊤ := by
  have hcont : ContinuousAt (fun x ↦ p + Φ x) 0 := by fun_prop
  have hlip : LipschitzWith ‖(Φ.symm : E →L[𝕜] F)‖₊ fun w ↦ Φ.symm (w - p) :=
    ((Φ.symm : E →L[𝕜] F).lipschitzWith.comp
      (LipschitzWith.id.sub (LipschitzWith.const p))).weaken (by simp)
  have hball : (fun x ↦ p + Φ x) ⁻¹' ball p r ∈ 𝓝 0 :=
    hcont.preimage_mem_nhds (by simpa using ball_mem_nhds p hr)
  obtain ⟨U, hU, hZU⟩ :=
    (hlip.lipschitzOnWith (s := ball p r)).exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
      hball (.of_forall fun x ↦ by simp) hd hZ
  obtain ⟨r', hr', hr'U⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hball)
  exact ⟨r', hr', fun x hx ↦ (hr'U hx).2, ne_top_of_le_ne_top hZU
    (measure_mono (inter_subset_inter_right _ fun x hx ↦ (hr'U hx).1))⟩
