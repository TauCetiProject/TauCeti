/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Analysis.Convolution.Convergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Dilation covariance of convolution

For `L¹`-normalized dilations `φ_t x = t⁻ⁿ φ (t⁻¹ • x)` (`TauCeti.dilationKernel`) on a
finite-dimensional real normed space `E` of dimension `n = finrank ℝ E` equipped with an additive
Haar measure `μ`, convolution satisfies the scaling identity

`(φ_t ⋆ f_s) y = s⁻ⁿ (φ_{t / s} ⋆ f) (s⁻¹ • y)`

for every positive scale `s > 0` (`TauCeti.convolution_dilationKernel_dilationKernel`).

## Main declarations

* `TauCeti.convolution_dilationKernel_dilationKernel`: dilation covariance of convolution with
  `TauCeti.dilationKernel`.
* `TauCeti.tendsto_eNorm_convolution_dilationKernel`: fixed-scale `L¹` convergence of
  `‖(φ_t ⋆ f_i) y‖ₑ` for an essentially bounded kernel `φ`.
-/

public section

open MeasureTheory Filter Topology Module ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [RCLike 𝕜]

/-- **Dilation covariance of convolution.** For positive scale `s > 0`,
`(φ_t ⋆ f_s) y = s⁻ⁿ (φ_{t / s} ⋆ f) (s⁻¹ • y)`. -/
theorem convolution_dilationKernel_dilationKernel (φ f : E → 𝕜) {t s : ℝ} (hs : 0 < s) (y : E) :
    (dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] dilationKernel s f) y =
      ((s ^ finrank ℝ E)⁻¹ : ℝ) •
        (dilationKernel (t / s) φ ⋆[lsmul 𝕜 𝕜, μ] f) (s⁻¹ • y) := by
  simp only [convolution_def, lsmul_apply, dilationKernel_def]
  have h1 : ∀ z : E,
      ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • ((s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (y - z))) =
      ((s ^ finrank ℝ E)⁻¹ : ℝ) •
        (((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z))) := fun z => by
    rw [smul_comm]
  simp_rw [h1, integral_smul]
  congr 1
  have hcomp := Measure.integral_comp_smul (μ := μ)
    (fun z : E => ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z))) s
  rw [abs_of_pos (by positivity : (0 : ℝ) < (s ^ finrank ℝ E)⁻¹)] at hcomp
  have hmul : ∫ z, ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z)) ∂μ =
      (s ^ finrank ℝ E) • ∫ w,
        ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • (s • w))) • f (s⁻¹ • (y - s • w)) ∂μ := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hmul, ← integral_smul]
  congr 1; ext w
  have hsub : s⁻¹ • (y - s • w) = s⁻¹ • y - w := by
    rw [smul_sub, inv_smul_smul₀ hs.ne']
  have hts : t⁻¹ • (s • w) = (t / s)⁻¹ • w := by
    rw [smul_smul, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  have hpow : (s ^ finrank ℝ E : ℝ) * (t ^ finrank ℝ E)⁻¹ = ((t / s) ^ finrank ℝ E)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
  rw [hsub, hts, smul_assoc, smul_smul, hpow, smul_assoc]

/-- Fixed-scale pointwise convergence of `‖(φ_t ⋆ f_i) y‖ₑ → ‖(φ_t ⋆ g) y‖ₑ` for an essentially
bounded kernel `φ` under `L¹` convergence `f_i → g`. -/
theorem tendsto_eNorm_convolution_dilationKernel {ι : Type*} {l : Filter ι} {φ : E → 𝕜} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) {f : ι → E → 𝕜} {g : E → 𝕜}
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun i => ∫⁻ z, ‖f i z - g z‖ₑ ∂μ) l (𝓝 0)) (y : E) :
    Tendsto (fun i => ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] f i) y‖ₑ) l
      (𝓝 ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] g) y‖ₑ) := by
  have hqmp := Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht.ne')
  have hk_meas : AEStronglyMeasurable (dilationKernel t φ) μ := by
    rw [show dilationKernel t φ = fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z) from
      funext (dilationKernel_def t φ)]
    exact (hφ_meas.comp_quasiMeasurePreserving hqmp).const_smul ((t ^ finrank ℝ E)⁻¹ : ℝ)
  have hk_bd : ∀ᵐ z ∂μ, ‖dilationKernel t φ z‖ ≤ (t ^ finrank ℝ E)⁻¹ * M := by
    filter_upwards [hqmp.ae hφ_bd] with z hz
    rw [dilationKernel_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg ht.le _))]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  exact tendsto_eNorm_convolution_of_tendsto_lintegral hk_meas hk_bd hf hg htend y

end TauCeti
