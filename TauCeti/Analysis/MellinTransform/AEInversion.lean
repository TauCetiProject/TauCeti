/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinInversion

import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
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

* `MellinConvergent.mellinInv_mellin_ae_eq`: Mellin inversion almost everywhere on `(0, ∞)`.
* `MellinConvergent.exists_continuousOn_ae_eq_of_support_inter_Ioi_subset`: under the same
  hypotheses, a function vanishing on the positive ray off a closed set `S` has a continuous
  representative there vanishing off the interior of `S`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini, G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Theorem 6.75, p. 174.
* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, (3.1.3)–(3.1.4), p. 80.

The proof of `MellinConvergent.mellinInv_mellin_ae_eq` is adapted from
B. Braams, `lean-SFIT`, `SFIT/Mellin/Inversion.lean`
(`SFIT.Mellin.mellinInv_mellin_ae_eq`), <https://github.com/bjbraams/lean-SFIT>.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Mellin inversion almost everywhere.** If the Mellin transform of `f` converges absolutely on
the line `Re s = c` and is integrable along it, then `mellinInv c (mellin f) x = f x` for almost
every `x > 0`. No continuity of `f` is assumed; compare Mathlib's `mellinInv_mellin_eq` at points
of continuity. -/
theorem MellinConvergent.mellinInv_mellin_ae_eq [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) (hF : VerticalIntegrable (mellin f) c) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), mellinInv c (mellin f) x = f x := by
  set g : ℝ → E := fun u ↦ Real.exp (-c * u) • f (Real.exp (-u)) with hg_def
  have hg : Integrable g := (TauCeti.mellinConvergent_ofReal_iff_integrable_exp_smul f c).mp hf
  -- On the line, the Mellin transform is the Fourier transform of `g` at `y = τ / (2π)`.
  have hline : (fun y : ℝ ↦ mellin f (c + 2 * π * y * I)) = 𝓕 g := by
    ext y
    rw [mellin_eq_fourier]
    simp [hg_def, field]
  have hinv := hg.fourierInv_fourier_ae_eq (hline ▸ hF.integrable_two_pi_mul)
  have he : MeasurableEmbedding fun u : ℝ ↦ Real.exp (-u) :=
    (Real.continuous_exp.comp continuous_neg).measurableEmbedding
      (Real.exp_injective.comp neg_injective)
  rw [← TauCeti.ae_multHaar_eq_ae_volume_Ioi, ← TauCeti.map_volume_exp_neg, he.ae_map_iff]
  filter_upwards [hinv] with u hu
  rw [mellinInv_eq_fourierInv c _ (Real.exp_pos _), Real.log_exp, neg_neg, hline, hu, hg_def]
  beta_reduce
  -- The prefactor `(e^{-u})^{-c} = e^{cu}` cancels the weight `e^{-cu}`.
  rw [← ofReal_neg, TauCeti.ofReal_exp_cpow_smul, smul_smul, ← Real.exp_add]
  simp

/-- If a function vanishes on the positive ray off a closed set `S` and its Mellin transform
converges absolutely and is integrable along a vertical line, it agrees almost everywhere
on the positive ray with a continuous function there vanishing off the interior of `S`. -/
theorem MellinConvergent.exists_continuousOn_ae_eq_of_support_inter_Ioi_subset
    [CompleteSpace E] {f : ℝ → E} {S : Set ℝ} {c : ℝ} (hf : MellinConvergent f c)
    (hF : VerticalIntegrable (mellin f) c) (hS : IsClosed S) (hs : Function.support f ∩ Ioi 0 ⊆ S) :
    ∃ g : ℝ → E, ContinuousOn g (Ioi 0) ∧ Function.support g ∩ Ioi 0 ⊆ interior S ∧
      g =ᵐ[volume.restrict (Ioi 0)] f := by
  let g := mellinInv c (mellin f)
  have hg : ContinuousOn g (Ioi 0) := TauCeti.continuousOn_mellinInv hF
  refine ⟨g, hg, interior_maximal ?_ (by
    rw [inter_comm]
    exact hg.isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl),
    hf.mellinInv_mellin_ae_eq hF⟩
  rintro x ⟨hx, hx₀⟩
  by_contra h
  have hz : f =ᶠ[nhds x] 0 := by
    filter_upwards [Ioi_mem_nhds hx₀, hS.isOpen_compl.mem_nhds h] with t ht ht'
    exact Function.notMem_support.mp fun hft ↦ ht' (hs ⟨hft, ht⟩)
  exact hx ((mellinInv_mellin_eq c f hx₀ hf hF
    (continuousAt_const.congr hz.symm)).trans hz.eq_of_nhds)
