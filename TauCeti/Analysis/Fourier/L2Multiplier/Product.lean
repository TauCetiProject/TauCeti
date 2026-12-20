/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Convolution

/-!
# Fourier multipliers of products with separated frequencies

A Fourier multiplier `T_m` on `L²` does not in general commute with multiplication by a function
`f`. It does so on those `g` for which the frequencies of `f` move those of `g` only within the
level sets of the symbol: if `m ξ = m (ξ - η)` whenever `η` is a frequency of `f` and `ξ - η` is a
frequency of `g`, then

`T_m (f g) = f · T_m g`

(`MeasureTheory.MemLp.fourierMultiplierCLM_mul_ae_eq`). Here `f, g ∈ L²` and `f` is essentially
bounded, so that both products lie in `L²`. On the Fourier side both are convolutions,
`∫ 𝓕 f(η) 𝓕 g(ξ - η) dη` multiplied by `m ξ` on the left and `∫ 𝓕 f(η) m(ξ - η) 𝓕 g(ξ - η) dη` on
the right.

For the sign function on the line this is Bedrosian's theorem on the Hilbert transform, in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Bedrosian`.

## Main results

* `MeasureTheory.MemLp.fourierMultiplierCLM_mul_ae_eq`: `T_m (f g) = f · T_m g` almost everywhere,
  for separated frequencies.

## References

* F. W. King, *Hilbert Transforms*, vol. 1, Cambridge University Press, 2009, Section 4.15, for
  the Hilbert transform.
-/

public section

open scoped ENNReal FourierTransform

namespace MeasureTheory.MemLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}

/-- **A Fourier multiplier of a product with separated frequencies.** Let `f, g ∈ L²` with `f`
essentially bounded, and let the bounded symbol `m` agree almost everywhere with `ψ`. If
`ψ ξ = ψ (ξ - η)` for almost all `ξ` and `η` with `𝓕 f(η) ≠ 0` and `𝓕 g(ξ - η) ≠ 0`, then
`T_m (f g) = f · T_m g` almost everywhere. -/
theorem fourierMultiplierCLM_mul_ae_eq (hf : MemLp f 2) (hf' : MemLp f ∞) (hg : MemLp g 2)
    {m : Lp ℂ ∞ (volume : Measure E)} {ψ : E → ℂ} (hm : m =ᵐ[volume] ψ)
    (hψ : ∀ᵐ ξ, ∀ᵐ η, (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) η ≠ 0 →
      (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E)) (ξ - η) ≠ 0 → ψ ξ = ψ (ξ - η)) :
    Lp.fourierMultiplierCLM ℂ m ((hf'.mul hg).toLp (f * g)) =ᵐ[volume]
      f * Lp.fourierMultiplierCLM ℂ m (hg.toLp g) := by
  set G : Lp ℂ 2 (volume : Measure E) := hg.toLp g
  set TG := Lp.fourierMultiplierCLM ℂ m G
  have hfg : MemLp (f * g) 2 := hf'.mul hg
  have hfTG : MemLp (f * ⇑TG) 2 := hf'.mul (Lp.memLp TG)
  have hTG : (𝓕 TG : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦ ψ ξ * 𝓕 G ξ := by
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 G), hm] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]
  suffices Lp.fourierMultiplierCLM ℂ m (hfg.toLp _) = hfTG.toLp _ from this ▸ hfTG.coeFn_toLp
  refine Lp.ext_fourier ?_
  rw [Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (hfg.toLp _)), hm,
    (hf.integrable_mul hg).coeFn_fourier_toLp hfg,
    (hf.integrable_mul (Lp.memLp TG)).coeFn_fourier_toLp hfTG, hψ] with ξ h₁ h₂ h₃ h₄ h₅
  have hTGξ := (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hTG
  -- Both transforms are convolutions; the integrands agree by the frequency separation. (The
  -- convolution theorem writes the product `f * g` as `fun x ↦ f x * g x`.)
  have h₆ : 𝓕 (f * g) ξ = _ := hf.fourier_mul_eq_integral_fourier_mul_fourier hg ξ
  have h₇ : 𝓕 (f * ⇑TG) ξ = _ :=
    hf.fourier_mul_eq_integral_fourier_mul_fourier (Lp.memLp TG) ξ
  rw [h₁, Pi.smul_apply', h₂, h₃, h₄, h₆, h₇, smul_eq_mul, ← integral_const_mul, Lp.toLp_coeFn]
  refine integral_congr_ae ?_
  filter_upwards [hTGξ, h₅] with η h₈ h₉
  rw [h₈]
  by_cases hF : (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) η = 0
  · rw [hF, zero_mul, zero_mul, mul_zero]
  by_cases hG : (𝓕 G : Lp ℂ 2 (volume : Measure E)) (ξ - η) = 0
  · rw [hG, mul_zero, mul_zero, mul_zero, mul_zero]
  rw [h₉ hF hG]
  ring

end MeasureTheory.MemLp
