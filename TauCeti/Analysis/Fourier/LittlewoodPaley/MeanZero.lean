/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSum
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# The `L²` square function of a Schwartz kernel of mean zero

Let `ψ` be a Schwartz function on a real inner product space `E` of finite dimension `n`, with
`∫ ψ = 0`, and let `ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)`, `j ∈ ℤ`. Then there is a constant `C` with

`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for all `f ∈ L²` with values in a complex Hilbert space.

This is the dyadic form of the square function bound used in section 7.2 "`BMO` and Carleson
measures" of the roadmap `RealVariableHarmonicAnalysis` (Fefferman–Stein): for `b ∈ BMO(ℝⁿ)` and a
Schwartz function `ψ` with `∫ ψ = 0`, the measure `|ψ_t * b(y)|² dy dt/t` is a Carleson measure, and
that proof bounds `∫_0^∞ ‖ψ_t * g‖²₂ dt/t` by Plancherel's theorem. The dyadic bound gives this
continuous bound: with `t = 2 ^ (-j) s`, the integral over `t > 0` is the integral over
`s ∈ [1, 2]` of `∑ j, ‖(ψ^{(s)})_j ⋆ g‖²₂`, where `ψ^{(s)} x = s ^ (-n) ψ (s⁻¹ x)` is again a
Schwartz function of integral zero, and the constant of the dyadic bound stays bounded for
`s ∈ [1, 2]`.

* `SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le`: the bound for the `ψ_j`. It
  is an instance of `TauCeti.tsum_eLpNorm_convolution_sq_le`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. I, §6.3 and Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Module
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace SchwartzMap

/-- **The `L²` square function bound for a Schwartz kernel of mean zero.** If `∫ ψ = 0`, there is a
constant `C` such that the dyadic dilates `ψ_j x = |(2 ^ j) ^ dim E| ψ (2 ^ j x)`, `j ∈ ℤ`, satisfy
`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space. -/
theorem exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {f : E → F}, MemLp f 2 → ∑' j : ℤ, eLpNorm
      ((|((2 : ℝ) ^ j) ^ finrank ℝ E| • ψ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(E, ℂ))
        ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := (𝓕 ψ).exists_forall_sum_norm_two_zpow_smul_sq_le
    (by rw [fourier_coe, Real.fourier_apply_zero, hψ])
  refine ⟨C.toNNReal, fun {f} hf ↦ ?_⟩
  rw [ENNReal.ofNNReal_toNNReal]
  refine TauCeti.tsum_eLpNorm_convolution_sq_le (fun j ↦ SchwartzMap.integrable _)
    (fun ξ s ↦ ?_) hf
  -- The Fourier transform of `ψ_j` is `ξ ↦ 𝓕 ψ (2 ^ (-j) ξ)`.
  have hk (j : ℤ) : 𝓕 (|((2 : ℝ) ^ j) ^ finrank ℝ E| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)) ξ = 𝓕 ψ ((2 : ℝ) ^ (-j) • ξ) := by
    rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply, smul_inv_smul₀
      (abs_ne_zero.2 (pow_ne_zero _ (zpow_ne_zero j two_ne_zero))), zpow_neg]
  simp only [← fourier_coe, hk]
  simpa using hC ξ (s.map (Equiv.neg ℤ).toEmbedding)

end SchwartzMap
