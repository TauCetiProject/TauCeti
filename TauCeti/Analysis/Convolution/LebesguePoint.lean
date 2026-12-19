/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Average
-- Proof-only: an additive Haar measure on a finite-dimensional space is invariant under negation.
import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: almost every point is a Lebesgue point for open balls.
import TauCeti.MeasureTheory.Covering.DensityTheorem
-- Proof-only: averages are invariant under the measure-preserving map `y ↦ x - y`.
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
-- Proof-only: the approximate-identity estimate for dilated kernels at a Lebesgue value.
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Approximate identities at Lebesgue points

Let `k` be an essentially bounded, compactly supported real or complex kernel on a
finite-dimensional real normed space `E` with an additive Haar measure `μ`, and write
`k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` for its dilations, where `d` is the dimension of `E`. For a function
`f` with values in a Banach space, integrable near `x`, suppose that `x` is a Lebesgue point of
`f` with value `v`: the mean oscillation `⨍_{ball x r} ‖f - v‖` tends to zero as `r → 0⁺`.
Then

`(k_ε ⋆ f)(x) = ∫ k_ε(y) • f (x - y) dy → (∫ k) • v`   as `ε → 0⁺`.

The kernel need not be nonnegative, continuous or normalized, and `f` need not be continuous at
`x`; the value `v` is prescribed by the Lebesgue point condition, not by the representative.
Since almost every point of a locally integrable function is a Lebesgue point for open balls,
`k_ε ⋆ f → (∫ k) • f` almost everywhere.

For a kernel bounded by `K` and supported in `ball 0 R`, the estimate
`TauCeti.norm_integral_comp_inv_smul_smul_sub_le`, applied to `y ↦ f (x - y)`, gives
`‖(k_ε ⋆ f)(x) - (∫ k) • v‖ ≤ K μ(ball 0 R) ⨍_{ball x (ε R)} ‖f - v‖`, since reflection about `x`
preserves `μ` and maps `ball 0 (ε R)` onto `ball x (ε R)`.

Mathlib proves the almost everywhere convergence for normalized smooth bump functions
(`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`); here the kernel is an arbitrary
bounded compactly supported dilation family, and convergence holds at every prescribed Lebesgue
value.

## Main declarations

* `TauCeti.convolution_tendsto_right_of_tendsto_average_norm_sub`: convergence of `k_ε ⋆ f` at a
  Lebesgue point with prescribed value.
* `TauCeti.ae_convolution_tendsto_right_of_locallyIntegrable`: almost everywhere convergence of
  `k_ε ⋆ f` to `(∫ k) • f` for a locally integrable `f`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Chapter I, Theorem 1.25.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter MeasureTheory Metric Module
open scoped Convolution ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [CompleteSpace V]

/-- **Approximate identities converge at Lebesgue points.** Let `k` be an essentially bounded,
compactly supported real or complex kernel, and let `f` be integrable near `x`. If `x` is a
Lebesgue point of `f` with value `v`, in the sense that `⨍_{ball x r} ‖f - v‖ → 0` as `r → 0⁺`,
then the convolutions of `f` with the dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` converge at `x` to
`(∫ k) • v` as `ε → 0⁺`. -/
theorem convolution_tendsto_right_of_tendsto_average_norm_sub (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) (hk_supp : HasCompactSupport k) {K : ℝ}
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {f : E → V} {x : E} (hf : IntegrableAtFilter f (𝓝 x) μ) {v : V}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ((fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • v)) := by
  -- Reflect about `x`: the map `y ↦ x - y` preserves `μ` and pulls `ball x r` back to `ball 0 r`.
  have hmp := μ.measurePreserving_sub_left x
  -- Mathlib has no apply lemma for `MeasurableEquiv.subLeft`; its coercion unfolds
  -- definitionally (through `Equiv.subLeft`) to `y ↦ x - y`. This is the only use of that defeq.
  have hcoe : ⇑(MeasurableEquiv.subLeft x) = fun y ↦ x - y := rfl
  have he : μ.map (MeasurableEquiv.subLeft x) = (1 : ℝ≥0∞) • μ := by
    rw [one_smul, hcoe]
    exact hmp.map_eq
  have hpre (r : ℝ) : (MeasurableEquiv.subLeft x) ⁻¹' ball x r = ball 0 r := by
    ext y
    simp [hcoe, dist_eq_norm]
  have hg : IntegrableAtFilter (fun y ↦ f (x - y)) (𝓝 0) μ := by
    obtain ⟨s, hs, hfs⟩ := hf
    refine ⟨(fun y ↦ x - y) ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage
      (measurableEmbedding_subLeft x)).2 hfs⟩
    exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs)
  have hv' : Tendsto (fun r ↦ ⨍ y in ball 0 r, ‖f (x - y) - v‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine hv.congr fun r ↦ ?_
    rw [← hpre r]
    exact (setAverage_comp_preimage_of_map_eq_smul he one_ne_zero ENNReal.one_ne_top
      (fun z ↦ ‖f z - v‖) (ball x r)).symm
  simp_rw [convolution_def, lsmul_apply]
  exact tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub k hk hk_supp hkK hg hv'

/-- **Approximate identities converge almost everywhere.** Let `k` be an essentially bounded,
compactly supported real or complex kernel and `f` a locally integrable function. Then for almost
every `x`, the convolutions of `f` with the dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` converge at `x`
to `(∫ k) • f x` as `ε → 0⁺`. -/
theorem ae_convolution_tendsto_right_of_locallyIntegrable (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) (hk_supp : HasCompactSupport k) {K : ℝ}
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {f : E → V} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto
      (fun ε : ℝ ↦ ((fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub μ hf] with x hx
  exact convolution_tendsto_right_of_tendsto_average_norm_sub k hk hk_supp hkK (hf x) hx

end TauCeti
