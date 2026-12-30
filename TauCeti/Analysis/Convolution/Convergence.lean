/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Uniform convergence of convolutions with bounded kernels

On a measurable additive group `G` with a left- and negation-invariant measure `μ`, convolving an
essentially bounded, a.e. strongly measurable kernel `k` with a.e. strongly measurable functions
`f i → g` in `L¹(μ)` converges uniformly on `G` (and hence pointwise via
`TendstoUniformly.tendsto_at`) for any continuous bilinear map `L`. Neither `f i` nor `g` needs to
be integrable individually: the difference of the convolution integrands has finite lower integral
eventually, and the Bochner integral vanishes on non-integrable functions.

If moreover `G` is a weakly locally compact topological group with its Borel sets and `μ` is
regular, then `k ⋆[L, μ] f` is continuous for integrable `f`, and so is `f ⋆[L, μ] k` if `G` is
commutative. For a scalar action on a group
written multiplicatively see `MeasureTheory.Integrable.continuous_integral_smul_comp_inv_mul`.

## Main declarations

* `MeasureTheory.tendstoUniformly_convolution_right_of_tendsto_lintegral`: uniform
  convergence of `k ⋆[L, μ] f i → k ⋆[L, μ] g`.
* `MeasureTheory.tendstoUniformly_convolution_left_of_tendsto_lintegral`: symmetric
  uniform convergence of `f i ⋆[L, μ] k → g ⋆[L, μ] k`.
* `MeasureTheory.continuous_convolution_of_ae_norm_le_of_integrable`: continuity of `k ⋆[L, μ] f`
  for integrable `f`, on a weakly locally compact topological group with regular `μ`.
* `MeasureTheory.continuous_convolution_of_integrable_of_ae_norm_le`: the same for `f ⋆[L, μ] k`, on
  a commutative group.
-/

public section

open Filter Topology
open scoped ENNReal Convolution

namespace MeasureTheory

variable {G 𝕜 E E' F ι : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- Uniform convergence of convolutions `k ⋆[L, μ] f i → k ⋆[L, μ] g` when `k` is a.e.
strongly measurable and essentially bounded, `f i` is eventually a.e. strongly measurable,
`g` is a.e. strongly measurable, and `f i → g` in `L¹(μ)`. -/
theorem tendstoUniformly_convolution_right_of_tendsto_lintegral
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {k : G → E} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M)
    {f : ι → G → E'} {g : G → E'}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) :
    TendstoUniformly (fun i => k ⋆[L, μ] f i) (k ⋆[L, μ] g) l := by
  rw [← tendstoUniformlyOn_univ]
  refine TauCeti.tendstoUniformlyOn_of_edist_le
    (u := fun i => ‖L‖ₑ * (ENNReal.ofReal M * ∫⁻ z, ‖f i z - g z‖ₑ ∂μ)) ?_ ?_
  · simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)) (Or.inr eNorm_ne_top)
  · filter_upwards [hf] with i hfi y _
    have hsub := (Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving
    rw [eDist_eq_eNorm_sub]
    refine (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
      ((L.aestronglyMeasurable_comp₂ hk_meas (hfi.comp_quasiMeasurePreserving hsub)).sub
        (L.aestronglyMeasurable_comp₂ hk_meas (hg.comp_quasiMeasurePreserving hsub)))).trans ?_
    simp_rw [← map_sub]
    refine (lintegral_enorm_convolution_integrand_le L μ y (f := k)
      (g := fun z => f i z - g z)).trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_sub_left_eq_self (fun z => ENNReal.ofReal M * ‖f i z - g z‖ₑ) y]
    refine lintegral_mono_ae (hk.mono fun z hz => ?_)
    gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hz

/-- Uniform convergence of convolutions `f i ⋆[L, μ] k → g ⋆[L, μ] k` when `k` is a.e.
strongly measurable and essentially bounded, `f i` is eventually a.e. strongly measurable,
`g` is a.e. strongly measurable, and `f i → g` in `L¹(μ)`. -/
theorem tendstoUniformly_convolution_left_of_tendsto_lintegral
    (L : E →L[𝕜] E' →L[𝕜] F) {l : Filter ι} {f : ι → G → E} {g : G → E}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0))
    {k : G → E'} {M : ℝ} (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M) :
    TendstoUniformly (fun i => f i ⋆[L, μ] k) (g ⋆[L, μ] k) l := by
  rw [← tendstoUniformlyOn_univ]
  refine TauCeti.tendstoUniformlyOn_of_edist_le
    (u := fun i => ‖L‖ₑ * (ENNReal.ofReal M * ∫⁻ z, ‖f i z - g z‖ₑ ∂μ)) ?_ ?_
  · simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)) (Or.inr eNorm_ne_top)
  · filter_upwards [hf] with i hfi y _
    have hsub := (Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving
    rw [eDist_eq_eNorm_sub]
    refine (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
      ((L.aestronglyMeasurable_comp₂ hfi (hk_meas.comp_quasiMeasurePreserving hsub)).sub
        (L.aestronglyMeasurable_comp₂ hg (hk_meas.comp_quasiMeasurePreserving hsub)))).trans ?_
    simp_rw [← sub_apply, ← map_sub]
    refine (lintegral_enorm_convolution_integrand_le L μ y (f := fun z => f i z - g z)
      (g := k)).trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((hsub.ae hk).mono fun z hz => ?_)
    rw [mul_comm]
    gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hz

omit [MeasurableAdd G] [MeasurableNeg G] in
/-- **Continuity of the convolution of a bounded and an integrable function.** Let `G` be a weakly
locally compact topological additive group with its Borel sets, and `μ` a regular left- and
negation-invariant measure. If `k` is a.e. strongly measurable with `‖k‖ ≤ M` almost everywhere and
`f` is integrable, then `k ⋆[L, μ] f` is continuous. -/
theorem continuous_convolution_of_ae_norm_le_of_integrable [TopologicalSpace G]
    [IsTopologicalAddGroup G] [BorelSpace G] [WeaklyLocallyCompactSpace G] [μ.Regular]
    [NormedSpace ℝ E'] (L : E →L[𝕜] E' →L[𝕜] F) {k : G → E} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ M) {f : G → E'}
    (hf : Integrable f μ) : Continuous (k ⋆[L, μ] f) := by
  choose u hu hle hcont hint using fun n : ℕ =>
    hf.exists_hasCompactSupport_lintegral_sub_le (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have hlim : Tendsto (fun n => ∫⁻ z, ‖u n z - f z‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le)
      fun n => (lintegral_congr fun _ => eNorm_sub_rev _ _).trans_le (hle n)
  exact (tendstoUniformly_convolution_right_of_tendsto_lintegral L hk_meas hk
    (.of_forall fun n => (hint n).aestronglyMeasurable) hf.aestronglyMeasurable hlim).continuous
      (.of_forall fun n => (hu n).continuous_convolution_right L
        ((memLp_top_of_bound hk_meas M hk).locallyIntegrable le_top) (hcont n))

/-- **Continuity of the convolution of an integrable and a bounded function.** This is
`MeasureTheory.continuous_convolution_of_ae_norm_le_of_integrable` with the factors exchanged, for a
commutative group `A`: `f ⋆[L, ν] k` is continuous if `f` is integrable and `k` is a.e. strongly
measurable with `‖k‖ ≤ M` almost everywhere. -/
theorem continuous_convolution_of_integrable_of_ae_norm_le {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [WeaklyLocallyCompactSpace A] [MeasurableSpace A]
    [BorelSpace A] {ν : Measure A} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [ν.Regular]
    [NormedSpace ℝ E] (L : E →L[𝕜] E' →L[𝕜] F) {f : A → E} (hf : Integrable f ν) {k : A → E'}
    {M : ℝ} (hk_meas : AEStronglyMeasurable k ν) (hk : ∀ᵐ z ∂ν, ‖k z‖ ≤ M) :
    Continuous (f ⋆[L, ν] k) := by
  rw [← convolution_flip]
  exact continuous_convolution_of_ae_norm_le_of_integrable L.flip hk_meas hk hf

end MeasureTheory
