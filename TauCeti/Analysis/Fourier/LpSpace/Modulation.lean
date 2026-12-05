/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Modulation in L²

Multiplying a square-integrable function by the character `x ↦ exp(2πi ⟪v, x⟫)` translates its
`L²` Fourier transform by `v`. This is the dual of
`MeasureTheory.Lp.coeFn_fourier_translateLp`, which turns translation into modulation, and it
follows from it because the inverse Fourier transform on `L²` is the reflected Fourier transform
(`MeasureTheory.Lp.coeFn_fourierInv`).

## Main declarations

* `MeasureTheory.Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul`: if `g` is almost
  everywhere `x ↦ exp(2πi ⟪v, x⟫) • f x`, then `𝓕 g = 𝓕 f (· - v)` in `L²`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I.
-/

public section

open scoped FourierTransform

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Modulation is translation on the Fourier side.** For `f ∈ L²`, if `g` is almost everywhere
the modulation `x ↦ exp(2πi ⟪v, x⟫) • f x`, then the `L²` Fourier transform of `g` is the
translate `ξ ↦ 𝓕 f (ξ - v)`. -/
theorem fourier_eq_translateLp_of_ae_eq_fourierChar_smul {f g : Lp F 2 (volume : Measure E)}
    {v : E} (hg : g =ᵐ[volume] fun x ↦ (𝐞 (inner ℝ v x) : ℂ) • f x) :
    (𝓕 g : Lp F 2 (volume : Measure E)) = volume.translateLp 2 (-v) (𝓕 f) := by
  set w := volume.translateLp 2 (-v) (𝓕 f : Lp F 2 (volume : Measure E))
  suffices g = 𝓕⁻ w by rw [this, FourierTransform.fourier_fourierInv_eq]
  -- `𝓕⁻ w x = 𝓕 w (-x) = exp(2πi ⟪v, x⟫) • 𝓕 (𝓕 f) (-x) = exp(2πi ⟪v, x⟫) • 𝓕⁻ (𝓕 f) x`.
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [hg, coeFn_fourierInv w, hneg.ae (coeFn_fourier_translateLp (-v) (𝓕 f)),
    coeFn_fourierInv (𝓕 f : Lp F 2 (volume : Measure E))] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, inner_neg_neg, ← h₄, FourierTransform.fourierInv_fourier_eq]

end MeasureTheory.Lp
