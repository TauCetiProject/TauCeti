/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinInversion

import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Mellin inversion almost everywhere

If `f` has an absolutely convergent Mellin transform on the line `Re s = c` and that transform is
integrable along the line, then the inverse Mellin integral
`mellinInv c (mellin f) x = (2π)⁻¹ ∫ x^{-(c+iτ)} mellin f (c + iτ) dτ` recovers `f x` for almost
every `x > 0`. No continuity of `f` is assumed; at points of continuity the identity is Mathlib's
`mellinInv_mellin_eq`.

Under the substitution `x = e^{-u}`, Mathlib's `mellin_eq_fourier` makes the transform on the line
the Fourier transform of the integrable function `u ↦ e^{-cu} f(e^{-u})`, and the result is
Tau Ceti's almost-everywhere `L¹` Fourier inversion
`MeasureTheory.Integrable.fourierInv_fourier_ae_eq`, transported back to `(0, ∞)` along the
exponential, which carries Lebesgue null sets to null sets.

## Main results

* `TauCeti.verticalIntegrable_mellin_iff_integrable_fourier`: the Mellin transform of `f` is
  integrable on the line `Re s = c` exactly when the Fourier transform of `u ↦ e^{-cu} f(e^{-u})`
  is integrable.
* `MellinConvergent.mellinInv_mellin_ae_eq`: Mellin inversion almost everywhere on `(0, ∞)`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini, G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Theorem 6.75, p. 174.
* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, (3.1.3)–(3.1.4), p. 80.

The proof is adapted from B. Braams, `lean-SFIT`, `SFIT/Mellin/Inversion.lean`
(`SFIT.Mellin.mellinInv_mellin_ae_eq`), <https://github.com/bjbraams/lean-SFIT>.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- The Mellin transform of `f` is integrable on the vertical line `Re s = c` if and only if the
Fourier transform of `u ↦ e^{-cu} f(e^{-u})` is integrable on `ℝ`. -/
theorem verticalIntegrable_mellin_iff_integrable_fourier (f : ℝ → E) (c : ℝ) :
    VerticalIntegrable (mellin f) c ↔
      Integrable (𝓕 fun u : ℝ ↦ Real.exp (-c * u) • f (Real.exp (-u))) := by
  have h2π : 2 * π ≠ 0 := by positivity
  have hline : (fun y : ℝ ↦ mellin f (c + y * I)) =
      fun y ↦ 𝓕 (fun u : ℝ ↦ Real.exp (-c * u) • f (Real.exp (-u))) (y / (2 * π)) := by
    ext y
    rw [mellin_eq_fourier]
    simp
  rw [VerticalIntegrable, hline, integrable_comp_div_iff _ h2π]

end TauCeti

/-- **Mellin inversion almost everywhere.** If the Mellin transform of `f` converges absolutely on
the line `Re s = c` and is integrable along it, then `mellinInv c (mellin f) x = f x` for almost
every `x > 0`. No continuity of `f` is assumed; compare Mathlib's `mellinInv_mellin_eq` at points
of continuity. -/
theorem MellinConvergent.mellinInv_mellin_ae_eq [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) (hF : VerticalIntegrable (mellin f) c) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), mellinInv c (mellin f) x = f x := by
  set g : ℝ → E := fun u ↦ Real.exp (-c * u) • f (Real.exp (-u)) with hg_def
  have hg : Integrable g := (TauCeti.mellinConvergent_ofReal_iff_integrable_exp_smul f c).mp hf
  have hinv := hg.fourierInv_fourier_ae_eq
    ((TauCeti.verticalIntegrable_mellin_iff_integrable_fourier f c).mp hF)
  -- On the line, the Mellin transform is the Fourier transform of `g` at `y = τ / (2π)`.
  have hline : (fun y : ℝ ↦ mellin f (c + 2 * π * y * I)) = 𝓕 g := by
    ext y
    rw [mellin_eq_fourier]
    simp [hg_def, field]
  have he : MeasurableEmbedding fun u : ℝ ↦ Real.exp (-u) :=
    (Real.continuous_exp.comp continuous_neg).measurableEmbedding
      (Real.exp_injective.comp neg_injective)
  rw [← TauCeti.ae_multHaar_eq_ae_volume_Ioi, ← TauCeti.map_volume_exp_neg, he.ae_map_iff]
  filter_upwards [hinv] with u hu
  rw [mellinInv_eq_fourierInv c _ (Real.exp_pos _), Real.log_exp, neg_neg, hline, hu, hg_def]
  beta_reduce
  -- The prefactor `(e^{-u})^{-c} = e^{cu}` cancels the weight `e^{-cu}`.
  have hw : (Real.exp (-u) : ℂ) ^ (-c : ℂ) * (Real.exp (-c * u) : ℂ) = 1 := by
    rw [← ofReal_neg, ← ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul, ← ofReal_mul,
      ← Real.exp_add]
    ring_nf
    simp
  rw [← Complex.coe_smul, smul_smul, hw, one_smul]
