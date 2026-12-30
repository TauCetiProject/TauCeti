/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Convolution.Moment

/-!
# Spatial moments of inverse Fourier transforms

The convolution estimate transfers finite spatial moments of an integrable kernel to
inverse Fourier transforms of bilinear products of its transform with a transformed
Schwartz test.
-/

public section
open MeasureTheory Real
open scoped FourierTransform SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bilinear pairing with the Fourier transform of a kernel with finite moment sends a
Schwartz test to a function with the same finite moment under inverse transform. -/
theorem integrable_norm_rpow_mul_norm_fourierInv_bilin {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (B : U →L[ℂ] V →L[ℂ] W)
    {β : ℝ} (hβ : 0 ≤ β)
    {K : E → U} (hi : Integrable K) (hw : Integrable fun x ↦ ‖x‖ ^ β * ‖K x‖)
    (φ : 𝓢(E, V)) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖𝓕⁻ (fun ξ ↦ B (𝓕 K ξ) (𝓕 φ ξ)) x‖) := by
  have h (x : E) := convolution_fourierInv_eq B hi (𝓕 φ : 𝓢(E, V)).integrable x
  simp only [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h
  simp_rw [← h]
  exact integrable_norm_rpow_mul_norm_convolution B hβ hi hw φ.integrable
    (φ.integrable_norm_rpow_mul_norm hβ)

end TauCeti
