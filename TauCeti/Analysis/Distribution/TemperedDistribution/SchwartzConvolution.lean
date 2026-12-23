/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier transforms of Schwartz regularizations and products

For a tempered distribution `u` with values in a complex Banach space and a scalar Schwartz
function `g`, the Fourier transform interchanges convolution with `g` and multiplication by
its transform. In particular, smoothing a distribution amounts to applying a Fourier multiplier.

Here `g ∗ u` denotes the function `x ↦ u (g (x - ·))`, embedded as a tempered distribution.
The pairing formula `TemperedDistribution.integral_smul_schwartzConvolution` reflects the kernel
when moving the convolution onto a test function. This reflection accounts for the distinction
between the Fourier transform and its inverse in the two rules.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Proposition 2.3.22 (11)–(12), p. 131.
-/

public section

open SchwartzMap FourierTransform

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform of the regularization `g ∗ u` is the product of `𝓕 g` and `𝓕 u`. -/
theorem fourier_schwartzConvolution (u : 𝓢'(E, F)) (g : 𝓢(E, ℂ)) :
    𝓕 (hasTemperateGrowth_schwartzConvolution u g).toTemperedDistribution =
      smulLeftCLM F ⇑(𝓕 g : 𝓢(E, ℂ)) (𝓕 u) := by
  ext φ
  simp only [fourier_apply, smulLeftCLM_apply_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, integral_smul_schwartzConvolution]
  have hreflect : compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv g = 𝓕 (𝓕 g) := by
    ext x
    simp [fourier_fourier_apply]
  rw [hreflect, ← fourier_pairing]
  congr 2
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply (𝓕 g).hasTemperateGrowth]

/-- The Fourier transform of the product `g • u` is the regularization of `𝓕 u` by `𝓕 g`. -/
theorem fourier_smulLeftCLM_schwartzMap (u : 𝓢'(E, F)) (g : 𝓢(E, ℂ)) :
    𝓕 (smulLeftCLM F ⇑g u) =
      (hasTemperateGrowth_schwartzConvolution (𝓕 u) (𝓕 g)).toTemperedDistribution := by
  ext φ
  simp only [fourier_apply, smulLeftCLM_apply_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, integral_smul_schwartzConvolution]
  rw [← fourierInv_apply_eq, ← fourierMultiplierCLM_eq_convolution,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]

end TemperedDistribution
