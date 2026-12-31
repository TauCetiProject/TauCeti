/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Continuous linear maps applied to wave packets

Let `θ` be a Schwartz function on a finite-dimensional real inner product space `E`. The wave
packet of frequency `ξ` and amplitude `θ` is `y ↦ exp(i ⟪y, ξ⟫) θ(y)`
(`SchwartzMap.cutoffExponential`). It is the inverse Fourier transform of a translate of `𝓕 θ`
(`SchwartzMap.cutoffExponential_one_eq_fourierInv`), so for a continuous linear map `L` on Schwartz
space the function `ξ ↦ L (exp(i ⟪·, ξ⟫) θ)` is the convolution of a tempered distribution with a
Schwartz function (`TemperedDistribution.schwartzConvolution`). Hence it is smooth, its derivative
in the direction `v` is its value for the amplitude `i ⟪·, v⟫ θ`, and integrating it against `𝓕 u`
gives `L (θ u)`.

## Main results

* `SchwartzMap.cutoffExponential_one_eq_fourierInv`: a wave packet is the inverse Fourier
  transform of a translate.
* `SchwartzMap.contDiff_apply_cutoffExponential_one`,
  `SchwartzMap.fderiv_apply_cutoffExponential_one`: `ξ ↦ L (exp(i ⟪·, ξ⟫) θ)` is smooth, with an
  explicit derivative.
* `SchwartzMap.integral_smul_apply_cutoffExponential_one`: Fourier inversion through wave packets,
  `∫ 𝓕 u(ζ) L (exp(2πi ⟪·, ζ⟫) θ) dζ = L (θ u)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, §18.1.
-/

public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap TemperedDistribution LineDeriv Real
open scoped ContDiff RealInnerProductSpace

namespace SchwartzMap

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The wave packet `y ↦ exp(i ⟪y, ξ⟫) θ(y)` is the inverse Fourier transform of the translate of
`𝓕 θ` by `ξ / 2π`, written as a reflected translate of `𝓕⁻ θ`. -/
theorem cutoffExponential_one_eq_fourierInv (θ : 𝓢(E, ℂ)) (ξ : E) :
    θ.cutoffExponential 1 ξ (1 : ℂ) =
      𝓕⁻ (reflectTranslateCLM ℂ ((2 * π)⁻¹ • ξ) (𝓕⁻ θ)) := by
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) (θ.cutoffExponential 1 ξ (1 : ℂ))]
  congr 1
  ext ζ
  rw [fourier_cutoffExponential θ one_ne_zero, reflectTranslateCLM_apply, fourierInv_coe,
    fourier_coe, Real.fourierInv_eq_fourier_neg]
  simp

/-- The tempered distribution `f ↦ L (𝓕⁻ f)`. -/
private def packetDistribution (L : 𝓢(E, ℂ) →L[ℂ] X) : 𝓢'(E, X) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    L ∘L (fourierInvCLM ℂ 𝓢(E, ℂ))

private theorem packetDistribution_apply (L : 𝓢(E, ℂ) →L[ℂ] X) (f : 𝓢(E, ℂ)) :
    packetDistribution L f = L (𝓕⁻ f) := by
  simp only [packetDistribution, ContinuousLinearMap.toPointwiseConvergenceCLM_apply]
  -- `𝓢'(E, X)` is a type synonym of `𝓢(E, ℂ) →L[ℂ] X` with the topology of pointwise
  -- convergence, and its coercion to functions is that of `L ∘L 𝓕⁻`.
  exact ContinuousLinearMap.comp_apply (M₃ := X) L (fourierInvCLM ℂ 𝓢(E, ℂ)) f

private theorem apply_cutoffExponential_one_eq (L : 𝓢(E, ℂ) →L[ℂ] X) (θ : 𝓢(E, ℂ)) (ξ : E) :
    L (θ.cutoffExponential 1 ξ (1 : ℂ)) =
      schwartzConvolution (packetDistribution L) (𝓕⁻ θ) ((2 * π)⁻¹ • ξ) := by
  rw [cutoffExponential_one_eq_fourierInv, schwartzConvolution_apply, packetDistribution_apply]

/-- A continuous linear map on Schwartz space, applied to the wave packets of a fixed amplitude,
depends smoothly on the frequency. -/
theorem contDiff_apply_cutoffExponential_one (L : 𝓢(E, ℂ) →L[ℂ] X) (θ : 𝓢(E, ℂ)) :
    ContDiff ℝ ∞ fun ξ ↦ L (θ.cutoffExponential 1 ξ (1 : ℂ)) := by
  simp only [apply_cutoffExponential_one_eq]
  exact (contDiff_schwartzConvolution _ _).comp (contDiff_const_smul _)

/-- The derivative of `ξ ↦ L (exp(i ⟪·, ξ⟫) θ)` in the direction `v` is
`L (exp(i ⟪·, ξ⟫) (i ⟪·, v⟫ θ))`. -/
theorem fderiv_apply_cutoffExponential_one (L : 𝓢(E, ℂ) →L[ℂ] X) (θ : 𝓢(E, ℂ)) (ξ v : E) :
    fderiv ℝ (fun ξ ↦ L (θ.cutoffExponential 1 ξ (1 : ℂ))) ξ v =
      L ((Complex.I • smulLeftCLM ℂ (⟪·, v⟫) θ).cutoffExponential 1 ξ (1 : ℂ)) := by
  simp only [apply_cutoffExponential_one_eq]
  have h := ((differentiable_schwartzConvolution (packetDistribution L) (𝓕⁻ θ)
    ((2 * π)⁻¹ • ξ)).hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).const_smul (2 * π)⁻¹)).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    fderiv_schwartzConvolution_apply, SchwartzMap.lineDerivOp_fourierInv_eq,
    FourierTransform.fourierInv_smul, FourierTransform.fourierInv_smul,
    schwartzConvolution_smul_right, schwartzConvolution_smul_right, Pi.smul_apply, Pi.smul_apply,
    ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Fourier inversion through wave packets.** Superposing the wave packets
`exp(2πi ⟪·, ζ⟫) θ` with the weights `𝓕 u ζ` gives `θ u`, and a continuous linear map `L` on
Schwartz space passes under the integral. -/
theorem integral_smul_apply_cutoffExponential_one [CompleteSpace X] (L : 𝓢(E, ℂ) →L[ℂ] X)
    (θ u : 𝓢(E, ℂ)) :
    ∫ ζ, 𝓕 u ζ • L (θ.cutoffExponential 1 ((2 * π) • ζ) (1 : ℂ)) = L (smulLeftCLM ℂ ⇑θ u) := by
  simp only [apply_cutoffExponential_one_eq, inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]
  rw [integral_smul_schwartzConvolution, packetDistribution_apply]
  congr 1
  ext x
  rw [fourierInv_convolution_apply, FourierTransform.fourierInv_fourier_eq,
    smulLeftCLM_apply_apply θ.hasTemperateGrowth, ContinuousLinearMap.lsmul_apply]
  have h : (𝓕⁻ (𝓕⁻ θ) : 𝓢(E, ℂ)) (-x) = θ x := by
    rw [fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg, ← fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
  simp [h]

end SchwartzMap
