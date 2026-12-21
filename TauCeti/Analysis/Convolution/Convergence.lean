/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young

/-!
# Uniform and pointwise convergence of convolutions with bounded kernels

On a measurable additive group `G` with a left- and negation-invariant measure `μ`, convolving an
essentially bounded, a.e. strongly measurable kernel `k` with a.e. strongly measurable functions
`f i → g` in `L¹(μ)` converges uniformly on `G` (and hence pointwise) for any continuous bilinear
map `L`. Neither `f i` nor `g` needs to be integrable individually: the difference of the
convolution integrands is integrable, and the Bochner integral vanishes on non-integrable functions.

## Main declarations

* `MeasureTheory.tendstoUniformly_convolution_of_ae_norm_le_of_tendsto_lintegral`: uniform
  convergence of `k ⋆[L, μ] f i → k ⋆[L, μ] g`.
* `MeasureTheory.tendsto_convolution_of_ae_norm_le_of_tendsto_lintegral`: pointwise
  convergence of `(k ⋆[L, μ] f i) y → (k ⋆[L, μ] g) y`.
* `MeasureTheory.tendstoUniformly_convolution_of_tendsto_lintegral_of_ae_norm_le`: symmetric
  uniform convergence of `f i ⋆[L, μ] k → g ⋆[L, μ] k`.
* `MeasureTheory.tendsto_convolution_of_tendsto_lintegral_of_ae_norm_le`: symmetric pointwise
  convergence of `(f i ⋆[L, μ] k) y → (g ⋆[L, μ] k) y`.
-/

public section

open Filter Topology
open scoped ENNReal Convolution

namespace MeasureTheory

private theorem tendstoUniformly_convolution_aux
    {G E'' F ι : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E'']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : ι → G → E''} {g : G → E''}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (M : ℝ) {A : ι → G → G → F} {B : G → G → F}
    (hconv : ∀ i, AEStronglyMeasurable (f i) μ → (∫⁻ z, ‖f i z - g z‖ₑ ∂μ) < ⊤ →
      ∀ y, Integrable (fun z => A i y z - B y z) μ)
    (hle : ∀ i y,
      ‖∫ z, (A i y z - B y z) ∂μ‖ₑ ≤ C * (ENNReal.ofReal M * ∫⁻ z, ‖f i z - g z‖ₑ ∂μ)) :
    TendstoUniformly (fun i y => ∫ z, A i y z ∂μ) (fun y => ∫ z, B y z ∂μ) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hbound : Tendsto (fun i => C * (ENNReal.ofReal M * ∫⁻ z, ‖f i z - g z‖ₑ ∂μ)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul htend
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hC)
  filter_upwards [hf, htend.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hbound.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hfi hfin hlt y
  rw [dist_comm, dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
  have hsub : ‖∫ z, A i y z ∂μ - ∫ z, B y z ∂μ‖ₑ ≤ ‖∫ z, (A i y z - B y z) ∂μ‖ₑ := by
    by_cases hB : Integrable (B y) μ
    · have hA : Integrable (A i y) μ := by
        simpa only [Pi.add_def, sub_add_cancel] using (hconv i hfi hfin y).add hB
      rw [← integral_sub hA hB]
    · have hA : ¬ Integrable (A i y) μ := fun hA => hB (by
        simpa only [Pi.sub_def, sub_sub_cancel] using hA.sub (hconv i hfi hfin y))
      simp only [integral_undef hA, integral_undef hB, sub_self, eNorm_zero, zero_le]
  exact hsub.trans_lt ((hle i y).trans_lt hlt)

variable {G 𝕜 E E' F ι : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- Uniform convergence of convolutions `k ⋆[L, μ] f i → k ⋆[L, μ] g` when `k` is a.e.
strongly measurable and essentially bounded, `f i` and `g` are a.e. strongly measurable, and
`f i → g` in `L¹(μ)`. -/
theorem tendstoUniformly_convolution_of_ae_norm_le_of_tendsto_lintegral
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {k : G → E} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M)
    {f : ι → G → E'} {g : G → E'}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) :
    TendstoUniformly (fun i => k ⋆[L, μ] f i) (k ⋆[L, μ] g) l := by
  refine tendstoUniformly_convolution_aux hf htend ‖L‖ₑ eNorm_ne_top M (fun i hfi hfin y => ?_)
    (fun i y => ?_)
  · simpa only [ConvolutionExistsAt, Function.comp_def, Pi.sub_apply, map_sub] using
      convolutionExists_of_ae_norm_le_of_integrable L hk_meas hk ⟨hfi.sub hg, hfin⟩ y
  · have h1 := enorm_convolution_le_lintegral (f := k) (g := f i - g) L μ y
    simp only [convolution_def, Pi.sub_apply, map_sub] at h1
    refine h1.trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_sub_left_eq_self (fun z => ENNReal.ofReal M * ‖f i z - g z‖ₑ) y]
    refine lintegral_mono_ae (hk.mono fun z hz => ?_)
    gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hz

/-- Pointwise convergence of convolutions `(k ⋆[L, μ] f i) y → (k ⋆[L, μ] g) y` when `k` is
a.e. strongly measurable and essentially bounded, `f i` and `g` are a.e. strongly measurable,
and `f i → g` in `L¹(μ)`. -/
theorem tendsto_convolution_of_ae_norm_le_of_tendsto_lintegral
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {k : G → E} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M)
    {f : ι → G → E'} {g : G → E'}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) (y : G) :
    Tendsto (fun i => (k ⋆[L, μ] f i) y) l (𝓝 ((k ⋆[L, μ] g) y)) :=
  (tendstoUniformly_convolution_of_ae_norm_le_of_tendsto_lintegral L hk_meas hk hf hg
    htend).tendsto_at y

/-- Uniform convergence of convolutions `f i ⋆[L, μ] k → g ⋆[L, μ] k` when `k` is a.e.
strongly measurable and essentially bounded, `f i` and `g` are a.e. strongly measurable, and
`f i → g` in `L¹(μ)`. -/
theorem tendstoUniformly_convolution_of_tendsto_lintegral_of_ae_norm_le
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {f : ι → G → E} {g : G → E}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0))
    {k : G → E'} {M : ℝ} (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M) :
    TendstoUniformly (fun i => f i ⋆[L, μ] k) (g ⋆[L, μ] k) l := by
  refine tendstoUniformly_convolution_aux hf htend ‖L‖ₑ eNorm_ne_top M (fun i hfi hfin y => ?_)
    (fun i y => ?_)
  · simpa only [ConvolutionExistsAt, Function.comp_def, Pi.sub_apply, map_sub,
      sub_apply] using
      convolutionExists_of_integrable_of_ae_norm_le L ⟨hfi.sub hg, hfin⟩ hk_meas hk y
  · have h1 := enorm_convolution_le_lintegral (f := f i - g) (g := k) L μ y
    simp only [convolution_def, Pi.sub_apply, map_sub, sub_apply] at h1
    refine h1.trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae
      (((Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae hk).mono fun z hz => ?_)
    rw [mul_comm]
    gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hz

/-- Pointwise convergence of convolutions `(f i ⋆[L, μ] k) y → (g ⋆[L, μ] k) y` when `k` is
a.e. strongly measurable and essentially bounded, `f i` and `g` are a.e. strongly measurable,
and `f i → g` in `L¹(μ)`. -/
theorem tendsto_convolution_of_tendsto_lintegral_of_ae_norm_le
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {f : ι → G → E} {g : G → E}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0))
    {k : G → E'} {M : ℝ} (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M) (y : G) :
    Tendsto (fun i => (f i ⋆[L, μ] k) y) l (𝓝 ((g ⋆[L, μ] k) y)) :=
  (tendstoUniformly_convolution_of_tendsto_lintegral_of_ae_norm_le L hf hg htend hk_meas
    hk).tendsto_at y

end MeasureTheory
