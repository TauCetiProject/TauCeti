/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Directional

/-!
# Directional Fourier multipliers from randomized line convolutions

Convolution along a vector `v` acts on integrable frequency data by the line Fourier
transform of the kernel at `⟪ξ, v⟫`. In particular a randomized estimate for a family of
line convolutions gives the same estimate for these multipliers along any unit direction.
The input need only belong to the inverse Fourier core. Neither the input nor its
directional convolutions need to be spatially integrable.

The identity is the line analogue of `Real.convolution_fourierInv_eq`. The bound uses
`TauCeti.eLpNorm_sum_smul_integral_sub_smul_le_of_convolution` on the spatial side.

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

/-- Convolution of an inverse Fourier transform along `v` has the line symbol evaluated
at the frequency component `⟪ξ, v⟫`. No normalization of `v` is necessary. -/
theorem MeasureTheory.Integrable.integral_smul_fourierInv_sub_smul [CompleteSpace X]
    {K : ℝ → ℂ} (hK : Integrable K) (hg : Integrable g) (v x : E) :
    (∫ t : ℝ, K t • 𝓕⁻ g (x - t • v)) = 𝓕⁻ (fun ξ ↦ 𝓕 K ⟪ξ, v⟫ • g ξ) x := by
  have hint : Integrable (Function.uncurry fun (t : ℝ) (ξ : E) ↦
      𝐞 ⟪ξ, x - t • v⟫ • (K t • g ξ)) (volume.prod volume) :=
    (hK.smul_prod hg).fourierChar_smul (φ := fun z ↦ ⟪z.2, x - z.1 • v⟫) (by fun_prop)
  calc
    _ = ∫ t : ℝ, ∫ ξ, 𝐞 ⟪ξ, x - t • v⟫ • (K t • g ξ) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [Real.fourierInv_eq, ← MeasureTheory.integral_smul]
      exact integral_congr_ae (.of_forall fun ξ ↦ by
        simp only [Circle.smul_def]
        exact smul_comm _ _ _)
    _ = ∫ ξ, ∫ t : ℝ, 𝐞 ⟪ξ, x - t • v⟫ • (K t • g ξ) := integral_integral_swap hint
    _ = _ := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [Real.fourier_real_eq, ← integral_smul_const, Circle.smul_def,
        ← MeasureTheory.integral_smul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [inner_sub_right, real_inner_smul_right, sub_eq_add_neg, Real.fourierChar.map_add_eq_mul]
      simp only [Circle.smul_def, smul_eq_mul, mul_smul]

namespace TauCeti

variable {ι Ω 𝕜 : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  [NormedField 𝕜] [NormedSpace 𝕜 X] [CompleteSpace X] {p : ℝ≥0∞}

/-- A randomized convolution estimate with real kernels on the line transfers to their
directional Fourier multipliers, with no change in the constant. -/
theorem eLpNorm_sum_smul_fourierInv_inner_le_of_convolution
    {K : ι → ℝ → ℝ} (hK : ∀ i, Integrable (K i))
    {r : ι → Ω → 𝕜} (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (hp : p ≠ 0) {C : ℝ≥0∞}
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
  exact eLpNorm_sum_smul_integral_sub_smul_le_of_convolution
    (fun i ↦ (hK i).aestronglyMeasurable) hr hp h hv hgp

end TauCeti
