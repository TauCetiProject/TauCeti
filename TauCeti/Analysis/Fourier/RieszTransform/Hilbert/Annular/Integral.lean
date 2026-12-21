/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.UniformTruncation

/-!
# Annular Hilbert integrals as bounded operators

Convolution with the integrable annular kernel `1 / (π t)` defines a bounded operator on
complex Banach-valued `Lᵖ`. Its representative is the classical annular integral.
Finite one-sided real-sign randomized martingale bounds give an operator bound independent
of both cutoffs. The operator is defined to be zero for nonpositive inner cutoffs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.1–5.2.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Convolution with the Hilbert kernel on the closed annulus `ε ≤ |t| ≤ R`.
For `ε ≤ 0` this is defined to be zero. For incomplete `X`, the Bochner integral
convention makes this the zero operator as well. -/
def hilbertAnnularIntegralLp (ε R : ℝ) :
    Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ) :=
  if hε : 0 < ε then
    Lp.addConvolutionL volume p ((integrable_truncatedHilbertKernel (R := R) hε).toL1 _)
  else 0

/-- The convolution formula for a positive inner cutoff. -/
theorem hilbertAnnularIntegralLp_eq {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    hilbertAnnularIntegralLp (X := X) p ε R =
      Lp.addConvolutionL volume p ((integrable_truncatedHilbertKernel (R := R) hε).toL1 _) := by
  rw [hilbertAnnularIntegralLp, dite_eq_left hε]

/-- Nonpositive inner cutoffs give the zero operator. -/
@[simp]
theorem hilbertAnnularIntegralLp_eq_zero {ε : ℝ} (hε : ε ≤ 0) (R : ℝ) :
    hilbertAnnularIntegralLp (X := X) p ε R = 0 := by
  rw [hilbertAnnularIntegralLp, dite_eq_right (not_lt.mpr hε)]

/-- The bounded annular operator agrees almost everywhere with the Bochner integral
of any representative of its input. For complete `X` this is the classical annular
integral; for incomplete `X` both sides are zero. -/
theorem hilbertAnnularIntegralLp_ae_eq {ε R : ℝ} (hε : 0 < ε)
    {f : ℝ → X} (hf : MemLp f p volume) :
    (hilbertAnnularIntegralLp p ε R (hf.toLp f) : ℝ → X) =ᵐ[volume]
      fun x ↦ ∫ t in {t : ℝ | ε ≤ |t| ∧ |t| ≤ R}, (Real.pi * t)⁻¹ • f (x - t) := by
  rw [hilbertAnnularIntegralLp_eq p hε]
  have h := Lp.coeFn_addConvolutionL_toL1_toLp
    (integrable_truncatedHilbertKernel (R := R) hε) hf
  refine h.trans (.of_forall fun x ↦ ?_)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  exact integral_truncatedHilbertKernel_smul ε R (fun t ↦ f (x - t))

/-- The same annular operator has the strict-cutoff Bochner integral representative
used for principal values on complete targets. For incomplete `X` both sides are zero.
Changing the four endpoints does not change the integral. -/
theorem hilbertAnnularIntegralLp_ae_eq_strict {ε R : ℝ} (hε : 0 < ε)
    {f : ℝ → X} (hf : MemLp f p volume) :
    (hilbertAnnularIntegralLp p ε R (hf.toLp f) : ℝ → X) =ᵐ[volume]
      fun x ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, (Real.pi * t)⁻¹ • f (x - t) := by
  refine (hilbertAnnularIntegralLp_ae_eq p hε hf).trans (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_truncatedHilbertKernel_smul]
  calc
    _ = ∫ t, ({t : ℝ | ε < |t| ∧ |t| < R}.indicator
        (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ))) t • f (x - t) :=
      integral_congr_ae ((truncatedHilbertKernel_ae_eq_indicator ε R).mono fun t ht ↦ by rw [ht])
    _ = _ := by
      rw [← Set.indicator_smul_left, integral_indicator (by measurability)]
      simp only [Complex.coe_smul]

variable [CompleteSpace X]

/-- Upper and lower real-sign randomized martingale bounds give a uniform operator bound
for every pair of cutoffs, including the zero operators outside the positive ordered case. -/
theorem norm_hilbertAnnularIntegralLp_le_of_randomBound {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : p ≠ ∞) {ε R : ℝ} :
    ‖hilbertAnnularIntegralLp (X := X) p ε R‖ ≤
      8 / Real.pi * (Real.log 2 * (A * B : ℝ≥0) + 3) := by
  by_cases hε : 0 < ε
  swap
  · rw [hilbertAnnularIntegralLp_eq_zero p (le_of_not_gt hε), norm_zero]
    positivity
  by_cases hεR : ε ≤ R
  swap
  · simp only [hilbertAnnularIntegralLp_eq p hε,
      truncatedHilbertKernel_eq_zero_of_lt (lt_of_not_ge hεR),
      Integrable.toL1_zero, map_zero, norm_zero]
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hb := (memLp_and_eLpNorm_integral_hilbertKernel_le_of_randomBound hA hB
    hp hε hεR f).2
  have heq := hilbertAnnularIntegralLp_ae_eq p (R := R) hε (Lp.memLp f)
  simp only [Lp.toLp_coeFn] at heq
  rw [← eLpNorm_congr_ae heq] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 8 / Real.pi * (Real.log 2 * (A * B : ℝ≥0) + 3))] using
    ENNReal.toReal_mono (by finiteness) hb

end TauCeti
