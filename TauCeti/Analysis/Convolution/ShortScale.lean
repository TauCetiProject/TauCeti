/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convolution.LebesguePoint
public import TauCeti.Analysis.Convolution.BroadDilation
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Geometric
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay

/-!
# Vanishing short scale averages of convolutions

For a bounded, compactly supported scalar kernel of integral zero, the logarithmic average
of its mass-preserving convolution dilations over `[a, ca]` vanishes at every Lebesgue point
as `a → 0⁺`, uniformly for `1 ≤ c ≤ C`. For finite-exponent Bochner `Lᵖ` inputs the same
averages vanish at every spatial point as `a → ∞`, without cancellation of the kernel.

The averages also vanish in Bochner `Lᵖ`: at zero for any integrable kernel of integral zero
and `1 ≤ p < ∞`, and at infinity for any integrable kernel and `1 < p < ∞`.

These estimates control the incomplete end intervals when a continuous scale average is
approximated by complete dyadic cells. In particular they apply to the odd Petermichl
correlation and the even Haar correlation in singular integral representations. The
radius-ratio bound is arbitrary, so the estimates include intervals between adjacent
dyadic scales. Neither UMD nor a separability assumption on the Banach target is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (continuous scale averages and their truncation errors).
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [CompleteSpace V]

/-- Short logarithmic averages of a cancelling kernel vanish uniformly at each prescribed
Lebesgue value of the input. The scale ratio varies over any fixed bounded interval. -/
theorem tendstoUniformlyOn_integral_inv_smul_convolution_nhdsGT_zero (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) (hkc : HasCompactSupport k) {K : ℝ}
    (hK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) (hk0 : ∫ y, k y ∂μ = 0)
    {f : E → V} {x : E} (hf : IntegrableAtFilter f (𝓝 x) μ) {v : V}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    (C : ℝ≥0) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 (C : ℝ)) := by
  apply intervalIntegral.tendstoUniformlyOn_integral_inv_smul_nhdsGT_zero
  simpa only [hk0, zero_smul] using
    convolution_tendsto_right_of_tendsto_average_norm_sub k hk hkc hK hf hv

/-- Almost every spatial point has uniformly vanishing short scale averages at zero for
a bounded compactly supported kernel of integral zero and a locally integrable input. -/
theorem ae_tendstoUniformlyOn_integral_inv_smul_convolution_nhdsGT_zero (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) (hkc : HasCompactSupport k) {K : ℝ}
    (hK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) (hk0 : ∫ y, k y ∂μ = 0)
    {f : E → V} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, ∀ C : ℝ≥0,
      TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ •
        ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
        (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 (C : ℝ)) := by
  filter_upwards [ae_convolution_tendsto_right_of_locallyIntegrable k hk hkc hK hf]
    with x hx C
  apply intervalIntegral.tendstoUniformlyOn_integral_inv_smul_nhdsGT_zero
  simpa only [hk0, zero_smul] using hx

/-- Short logarithmic averages of broad convolutions vanish uniformly at every spatial
point for finite-exponent `Lᵖ` inputs. No cancellation is required, and `p = 1` is allowed. -/
theorem tendstoUniformlyOn_integral_inv_smul_convolution_atTop [Nontrivial E]
    (k : E → 𝕜) (hk : AEStronglyMeasurable k μ) (hkc : HasCompactSupport k) {K : ℝ}
    (hK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {f : E → V} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (x : E) (C : ℝ≥0) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (fun _ ↦ 0) atTop (Icc 1 (C : ℝ)) :=
  intervalIntegral.tendstoUniformlyOn_integral_inv_smul_atTop
    (tendsto_convolution_dilation_atTop k hk hkc hK hf hp hp_top x) C

end TauCeti

namespace MeasureTheory.Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Short logarithmic convolution averages vanish uniformly in Bochner `Lᵖ` at zero
for any integrable kernel of integral zero and every finite exponent at least one. -/
theorem tendstoUniformlyOn_integral_inv_smul_addConvolutionL_nhdsGT_zero
    {k : E → 𝕜} (hk : Integrable k μ) (hk0 : ∫ y, k y ∂μ = 0)
    (hp : p ≠ ∞) (f : Lp V p μ) (C : ℝ≥0) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 (C : ℝ)) := by
  apply TauCeti.intervalIntegral.tendstoUniformlyOn_integral_inv_smul_nhdsGT_zero
  simpa only [hk0, zero_smul] using TauCeti.tendsto_addConvolutionL_comp_inv_smul hp hk f

omit [CompleteSpace V] in
/-- Short logarithmic convolution averages vanish uniformly in Bochner `Lᵖ` at infinity
for every integrable kernel and `1 < p < ∞`, without a cancellation assumption. -/
theorem tendstoUniformlyOn_integral_inv_smul_addConvolutionL_atTop [Nontrivial E]
    {k : E → 𝕜} (hk : Integrable k μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp V p μ) (C : ℝ≥0) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f)
      (fun _ ↦ 0) atTop (Icc 1 (C : ℝ)) :=
  TauCeti.intervalIntegral.tendstoUniformlyOn_integral_inv_smul_atTop
    (hk.tendsto_addConvolutionL_inv_pow_finrank_smul_comp_inv_smul_atTop hp hp_top f) C

end MeasureTheory.Integrable
