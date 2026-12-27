/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Directional
import TauCeti.Analysis.Fourier.Multiplier.Measure

/-!
# Directional Fourier multipliers from randomized line convolutions

Convolution along a vector `v` acts on integrable frequency data by the line Fourier
transform of the kernel at `⟪ξ, v⟫`. In particular a randomized estimate for a family of
line convolutions gives the same estimate for these multipliers along any unit direction.
The input need only belong to the inverse Fourier core. Neither the input nor its
directional convolutions need to be spatially integrable.

The membership result specializes `MeasureTheory.Integrable.eLpNorm_fourierInv_integral_smul_le`
to the map `t ↦ t • v`. The randomized bound combines
`MeasureTheory.Integrable.integral_smul_fourierInv_sub_smul` with
`TauCeti.eLpNorm_sum_smul_integral_smul_comp_sub_smul_le_of_convolution` on the spatial side.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal Convolution FourierTransform RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {g : E → X}

/-- A directional Fourier multiplier given by an integrable line kernel preserves
`Lᵖ` membership of inverse transforms for `1 ≤ p ≤ ∞`, along any vector `v`. -/
theorem MeasureTheory.Integrable.memLp_fourierInv_fourier_inner_smul
    {K : ℝ → ℂ} (hK : Integrable K) (hg : Integrable g) {p : ℝ≥0∞}
    (hgp : MemLp (𝓕⁻ g) p volume) (hp : 1 ≤ p) (v : E) :
    MemLp (𝓕⁻ fun ξ ↦ 𝓕 K ⟪ξ, v⟫ • g ξ) p volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  have h := hK.eLpNorm_fourierInv_integral_smul_le hg
    (ContinuousLinearMap.toSpanSingleton ℝ v) hp
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left,
    real_inner_comm v, Real.fourier_real_eq] using
    h.trans_lt (ENNReal.mul_lt_top hK.hasFiniteIntegral hgp.eLpNorm_lt_top)

namespace TauCeti

variable {ι Ω 𝕜 : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  [TopologicalSpace 𝕜] [SMul 𝕜 X] [ContinuousSMul 𝕜 X] {p : ℝ≥0∞}

/-- A randomized convolution estimate with real kernels on the line transfers to their
directional Fourier multipliers, with no change in the constant. -/
theorem eLpNorm_sum_smul_fourierInv_fourier_inner_smul_le_of_convolution
    {K : ι → ℝ → ℝ} (hK : ∀ i, Integrable (K i))
    {r : ι → Ω → 𝕜} (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    {C : ℝ≥0∞}
    (h : ∀ f : ℝ → X, MemLp f p volume →
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, r i z.2 • (K i ⋆ f) z.1) p (volume.prod μ) ≤
        C * eLpNorm f p volume)
    {v : E} (hv : ‖v‖ = 1) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ (K i t : ℂ)) ⟪ξ, v⟫ • g ξ) z.1) p (volume.prod μ) ≤
        C * eLpNorm (𝓕⁻ g) p volume := by
  have heq (i : ι) (x : E) : (∫ t : ℝ, K i t • 𝓕⁻ g (x - t • v)) =
      𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ (K i t : ℂ)) ⟪ξ, v⟫ • g ξ) x := by
    have hi : Integrable (fun t ↦ (K i t : ℂ)) := (hK i).ofReal
    simpa only [Complex.coe_smul] using hi.integral_smul_fourierInv_sub_smul hg v x
  simp_rw [← heq]
  exact eLpNorm_sum_smul_integral_smul_comp_sub_smul_le_of_convolution
    (fun i ↦ (hK i).aestronglyMeasurable) hr h hv hgp

end TauCeti
