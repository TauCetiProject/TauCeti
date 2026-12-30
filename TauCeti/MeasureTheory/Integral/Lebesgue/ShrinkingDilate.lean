/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Lower Lebesgue integrals over shrinking dilates of a bounded set

Let `s` be a bounded subset of a normed space and let the scalars `c i` tend to infinity. The
dilates `{x | c i • x ∈ s}` shrink to the origin, so the integrals over them of a function that is
integrable near the origin tend to `0`, provided the origin is a null set
(`MeasureTheory.tendsto_setLIntegral_preimage_smul_zero`). Neither the function nor `s` need be
measurable.
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Integrals over shrinking dilates.** If `Φ` has finite integral over a neighbourhood `U` of
`0`, the point `0` is a null set, `s` is bounded and the scalars `c i` tend to infinity, then the
integrals of `Φ` over the dilates `{x | c i • x ∈ s}` tend to `0`. -/
theorem tendsto_setLIntegral_preimage_smul_zero {𝕜 E ι : Type*} [SeminormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} (hμ : μ {0} = 0) {Φ : E → ℝ≥0∞} {U s : Set E}
    (hU : U ∈ 𝓝 0) (hΦ : ∫⁻ x in U, Φ x ∂μ ≠ ∞) (hs : IsBounded s) {c : ι → 𝕜} {l : Filter ι}
    (hc : Tendsto c l (cobounded 𝕜)) :
    Tendsto (fun i ↦ ∫⁻ x in (c i • ·) ⁻¹' s, Φ x ∂μ) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hs.exists_norm_le
  have hc' : Tendsto (fun i ↦ ‖c i‖) l atTop := tendsto_norm_cobounded_atTop.comp hc
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  -- the closed balls about `0` have integrals tending to the integral over `{0}`
  have hball : Tendsto (fun r ↦ μ.withDensity Φ (cthickening r {0})) (𝓝 0) (𝓝 0) := by
    have hfin : μ.withDensity Φ (cthickening ε {0}) ≠ ∞ := by
      rw [cthickening_singleton _ hε.le, withDensity_apply _ measurableSet_closedBall]
      exact ((lintegral_mono_set hεU).trans_lt hΦ.lt_top).ne
    simpa [withDensity_absolutelyContinuous μ Φ hμ] using
      tendsto_measure_cthickening_of_isClosed ⟨ε, hε, hfin⟩ isClosed_singleton
  -- the dilate by `c i` lies in the closed ball of radius `M / ‖c i‖`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hball.comp (hc'.const_div_atTop M)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc'.eventually_gt_atTop 0] with i hi
  refine (lintegral_mono_set fun x hx ↦ ?_).trans (withDensity_apply_le _ _)
  refine mem_cthickening_of_dist_le x 0 _ _ rfl ?_
  rw [dist_zero_right, le_div_iff₀ hi, mul_comm, ← norm_smul]
  exact hM _ hx

end MeasureTheory
