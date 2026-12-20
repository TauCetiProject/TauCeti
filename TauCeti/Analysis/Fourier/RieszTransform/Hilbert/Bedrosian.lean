/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.Product
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Bedrosian's theorem on the Hilbert transform of a product

Let `f, g ∈ L²(ℝ)` have separated spectra: for some `a`, the Fourier transform of `f` vanishes
almost everywhere on `|ξ| > a` and that of `g` almost everywhere on `|ξ| < a`. Then the Hilbert
transform of the product sees only the high-frequency factor,

`H (f g) = f · H g`

almost everywhere. This is **Bedrosian's theorem**
(`MeasureTheory.MemLp.rieszTransform_mul_of_fourier_support`). In signal processing `f` is the
slowly varying envelope and `g` the carrier.

The Hilbert transform is here the bounded operator `H = TauCeti.rieszTransform ℂ (1 : ℝ)` on
`L²(ℝ)` with symbol `-i sign ξ`; the theorem is stated for the multiples `v H` as well. The
product `f g` lies in `L²` because `f` is essentially bounded
(`MeasureTheory.MemLp.memLp_top_of_fourier_support`).

The two spectra may meet at the frequencies `±a`. For `a ≤ 0` the hypothesis on `f` forces
`f = 0`, and the identity is trivial.

## Main results

* `MeasureTheory.MemLp.memLp_top_of_fourier_support`: a band-limited `L²` function is essentially
  bounded.
* `MeasureTheory.MemLp.rieszTransform_mul_of_fourier_support`: Bedrosian's theorem.

## References

* F. W. King, *Hilbert Transforms*, vol. 1, Cambridge University Press, 2009, Section 4.15,
  (4.257), p. 184.
-/

public section

open scoped ENNReal FourierTransform

namespace MeasureTheory.MemLp

variable {f g : ℝ → ℂ} {a : ℝ}

/-- A band-limited `L²` function is essentially bounded: if `f ∈ L²(ℝ)` and `𝓕 f` vanishes almost
everywhere on `|ξ| > a`, then `f ∈ L^∞`. -/
theorem memLp_top_of_fourier_support (hf : MemLp f 2)
    (hfs : ∀ᵐ ξ, a < |ξ| → (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0) :
    MemLp f ∞ := by
  refine (memLp_congr_ae hf.coeFn_toLp).1 (Lp.memLp_top_of_integrable_fourier
    (Lp.integrable_of_ae_bandlimited (t := 2 * Real.pi * a) _ ?_))
  filter_upwards [hfs] with ξ hξ h
  exact hξ (lt_of_mul_lt_mul_left h Real.two_pi_pos.le)

/-- **Bedrosian's theorem.** If `f, g ∈ L²(ℝ)`, `𝓕 f` vanishes almost everywhere on `|ξ| > a` and
`𝓕 g` vanishes almost everywhere on `|ξ| < a`, then `f g ∈ L²(ℝ)` and `H_v (f g) = f · H_v g`
almost everywhere, where `H_v` is the multiplier with symbol `-i v sign ξ`. For `v = 1` this is the
Hilbert transform on `L²(ℝ)`. -/
theorem rieszTransform_mul_of_fourier_support (hf : MemLp f 2) (hg : MemLp g 2)
    (hfs : ∀ᵐ ξ, a < |ξ| → (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0)
    (hgs : ∀ᵐ ξ, |ξ| < a → (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0) (v : ℝ) :
    ∃ hfg : MemLp (f * g) 2, TauCeti.rieszTransform ℂ v (hfg.toLp (f * g)) =ᵐ[volume]
      f * TauCeti.rieszTransform ℂ v (hg.toLp g) := by
  have hf' := hf.memLp_top_of_fourier_support hfs
  refine ⟨hf'.mul hg, ?_⟩
  rw [TauCeti.rieszTransform_def]
  refine hf.fourierMultiplierCLM_mul_ae_eq hf' hg (TauCeti.coeFn_rieszSymbolLp v)
    (.of_forall fun ξ ↦ ?_)
  filter_upwards [hfs, (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hgs,
    Measure.ae_ne volume a, Measure.ae_ne volume (-a)] with η h₁ h₂ ha ha' hF hG
  -- Here `|η| < a ≤ |ξ - η|`, so `ξ` and `ξ - η` have the same sign.
  have hη : |η| < a := (not_lt.1 fun h ↦ hF (h₁ h)).lt_of_ne fun h ↦
    (eq_or_eq_neg_of_abs_eq h).elim ha ha'
  have hξη : a ≤ |ξ - η| := not_lt.1 fun h ↦ hG (h₂ h)
  rw [TauCeti.rieszSymbol_real, TauCeti.rieszSymbol_real]
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hη
  rcases le_abs'.1 hξη with h | h
  · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
  · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]

end MeasureTheory.MemLp
