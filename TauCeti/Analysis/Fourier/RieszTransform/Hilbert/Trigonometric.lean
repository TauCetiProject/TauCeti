/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Truncation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.AnnularLimits
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Hilbert transforms of trigonometric functions

Nonzero constants and, for `a ≠ 0`, the functions `t ↦ cos (a t)`, `t ↦ sin (a t)` and
`t ↦ exp (i a t)` are not integrable against the Hilbert kernel `1 / (π t)` near infinity, so
their Hilbert transforms are limits of the doubly truncated integrals

`∫_{ε < |t| < R} f (x - t) / (π t) dt`

as `ε → 0⁺` and `R → ∞` independently. For every real frequency `a`, with `sign 0 = 0`,

* `exp (i a ·) ↦ -i sign a exp (i a ·)`,
* `cos (a ·) ↦ sign a sin (a ·)`,
* `sin (a ·) ↦ -sign a cos (a ·)`,

and constants have vanishing truncations. The exponential is an eigenfunction already of each
truncation, with eigenvalue the Fourier transform of the truncated kernel at `a / (2 π)`; the
other statements follow from this one.

## Main results

* `TauCeti.integral_hilbertKernel_smul_const`: the truncations of a constant vanish.
* `TauCeti.integral_hilbertKernel_smul_exp`: the truncations of `exp (i a ·)`.
* `TauCeti.tendsto_integral_hilbertKernel_smul_exp`,
  `TauCeti.tendsto_integral_hilbertKernel_smul_cos` and
  `TauCeti.tendsto_integral_hilbertKernel_smul_sin`: the three limits.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009,
  (3.110)–(3.114), p. 103.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform

namespace TauCeti

/-- The doubly truncated Hilbert integral of a constant vanishes, for arbitrary cutoffs. -/
theorem integral_hilbertKernel_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε R : ℝ) (c : E) :
    ∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, (Real.pi * t)⁻¹ • c = 0 := by
  refine setIntegral_eq_zero_of_odd ?_ (.of_forall fun t ↦ ?_)
  · ext t
    simp only [Set.mem_neg, mem_ofPred_eq, abs_neg]
  · rw [mul_neg, inv_neg, neg_smul]

/-- **Exponentials are eigenfunctions of the truncated Hilbert transform.** For arbitrary cutoffs
the eigenvalue is the Fourier transform of the truncated Hilbert kernel at `a / (2 π)`. -/
theorem integral_hilbertKernel_smul_exp (ε R a x : ℝ) :
    ∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, (Real.pi * t)⁻¹ • cexp (a * (x - t : ℝ) * I) =
      𝓕 (truncatedHilbertKernel ε R) (a / (2 * Real.pi)) * cexp (a * x * I) := by
  rw [fourier_truncatedHilbertKernel_eq_integral, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hexp : cexp (a * (x - t : ℝ) * I) =
      cexp ((-2 * Real.pi * t * (a / (2 * Real.pi)) : ℝ) * I) * cexp (a * x * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp only [hexp, Complex.real_smul]
  ring

/-- **The Hilbert transform of `exp (i a ·)` is `-i sign a exp (i a ·)`**, as the limit of the
doubly truncated integrals when the cutoffs tend independently to zero and infinity. The limit is
zero for `a = 0`. -/
theorem tendsto_integral_hilbertKernel_smul_exp (a x : ℝ) :
    Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • cexp (a * (x - t : ℝ) * I))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-I * Real.sign a * cexp (a * x * I))) := by
  have hsign : Real.sign (a / (2 * Real.pi)) = Real.sign a := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [Real.sign_of_neg ha, Real.sign_of_neg (div_neg_of_neg_of_pos ha Real.two_pi_pos)]
    · rw [zero_div]
    · rw [Real.sign_of_pos ha, Real.sign_of_pos (div_pos ha Real.two_pi_pos)]
  simp only [integral_hilbertKernel_smul_exp]
  simpa only [hsign] using
    (tendsto_fourier_truncatedHilbertKernel (a / (2 * Real.pi))).mul_const (cexp (a * x * I))

/-- A real-linear functional may be applied inside the limit for the exponential. -/
private theorem tendsto_integral_hilbertKernel_smul_clm (L : ℂ →L[ℝ] ℝ) (a x : ℝ) :
    Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • L (cexp (a * (x - t : ℝ) * I)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (L (-I * Real.sign a * cexp (a * x * I)))) := by
  refine ((L.continuous.tendsto _).comp
    (tendsto_integral_hilbertKernel_smul_exp a x)).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with r hr
  have hint : IntegrableOn (fun t : ℝ ↦ (Real.pi * t)⁻¹ • cexp (a * (x - t : ℝ) * I))
      {t : ℝ | r.1 < |t| ∧ |t| < r.2} := by
    refine (integrableOn_hilbertKernel_smul (b := r.2) hr.1 ?_).mono_set
      fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
    have hcont : Continuous fun t : ℝ ↦ cexp (a * (x - t : ℝ) * I) := by fun_prop
    exact (hcont.integrableOn_Icc (a := -r.2) (b := r.2)).mono_set fun t ht ↦ abs_le.1 ht.2
  simp only [Function.comp_apply, ← L.integral_comp_comm hint, map_smul]

/-- **The Hilbert transform of `cos (a ·)` is `sign a sin (a ·)`**, as the limit of the doubly
truncated integrals when the cutoffs tend independently to zero and infinity. -/
theorem tendsto_integral_hilbertKernel_smul_cos (a x : ℝ) :
    Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • Real.cos (a * (x - t)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.sign a * Real.sin (a * x))) := by
  simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using tendsto_integral_hilbertKernel_smul_clm reCLM a x

/-- **The Hilbert transform of `sin (a ·)` is `-sign a cos (a ·)`**, as the limit of the doubly
truncated integrals when the cutoffs tend independently to zero and infinity. -/
theorem tendsto_integral_hilbertKernel_smul_sin (a x : ℝ) :
    Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • Real.sin (a * (x - t)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(Real.sign a * Real.cos (a * x)))) := by
  simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using tendsto_integral_hilbertKernel_smul_clm imCLM a x

end TauCeti
