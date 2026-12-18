/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Fourier.Multiplier.Integral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Frequency localization of piecewise differentiable scalar symbols

A scalar symbol on a bounded interval is the difference of its right endpoint value
and an integral of its derivative against interval projections. Consequently a Hilbert
multiplier bound controls the localized symbol by its endpoint norm plus the integral
of the derivative norm. This is the one-dimensional localization estimate used to remove
piecewise smooth Fourier cutoffs from sharp frequency projections.

The fibre can be any complex Banach space, and the exponent can include either endpoint.
Only continuity on the closed interval, differentiability outside a countable subset of its
interior, and integrability of the derivative are needed; no behavior outside the interval
is prescribed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {a b : ℝ} {s : Set ℝ} {φ : ℝ → ℂ}

/-- Integrating the interval projection with variable right endpoint gives the corresponding
primitive of its scalar weight. The lower endpoint is fixed and the frequency is interior. -/
theorem setIntegral_smul_intervalProjectionSymbol {d : ℝ → ℂ} {ξ : ℝ}
    (hξ : ξ ∈ Ioo a b) :
    (∫ t in Icc a b, d t • intervalProjectionSymbol X a t ξ) =
      (∫ t in ξ..b, d t) • ContinuousLinearMap.id ℂ X := by
  have heq : (fun t ↦ d t • intervalProjectionSymbol X a t ξ) =
      (Ioi ξ).indicator (fun t ↦ d t • ContinuousLinearMap.id ℂ X) := by
    funext t
    simp [intervalProjectionSymbol_apply, hξ.1, indicator, mem_Ioi]
  have hinter : Icc a b ∩ Ioi ξ = Ioc ξ b := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    grind
  rw [heq, setIntegral_indicator measurableSet_Ioi, hinter, integral_smul_const,
    intervalIntegral.integral_of_le hξ.2.le]

/-- A continuous, piecewise differentiable scalar symbol localized to an interval is its
right endpoint value times the interval projection, minus the integral of its derivative
times shorter projections.
The formula permits countably many nondifferentiability points and also holds at the endpoints,
where the localized symbol vanishes. -/
theorem indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol
    (hs : s.Countable) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ φ t)
    (hi : IntervalIntegrable (deriv φ) volume a b) (ξ : ℝ) :
    (Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ξ =
      φ b • intervalProjectionSymbol X a b ξ -
        ∫ t in Icc a b, deriv φ t • intervalProjectionSymbol X a t ξ := by
  have hstep (c : ℂ) (t : ℝ) :
      (Ioo a t).indicator (fun _ ↦ c • ContinuousLinearMap.id ℂ X) ξ =
        c • intervalProjectionSymbol X a t ξ := by
    by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]
  simpa only [hstep] using
    indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable
      (f := fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
      (d := fun t ↦ deriv φ t • ContinuousLinearMap.id ℂ X) hs (hφ.smul continuousOn_const)
      (fun t ht ↦ (hd t ht).hasDerivAt.smul_const (ContinuousLinearMap.id ℂ X))
      (hi.smul_continuousOn continuousOn_const) ξ

variable {p : ℝ≥0∞} {C : ℝ≥0}

/-- Uniform interval-projection bounds control an interval-localized scalar symbol by its
right endpoint norm plus the integral of its derivative norm, allowing countably many
nondifferentiability points. The estimate includes `p = ∞`. -/
theorem FourierMultiplierBound.localized
    (hI : ∀ t, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ φ t)
    (hi : IntegrableOn (deriv φ) (Icc a b)) :
    FourierMultiplierBound p
      ((Ioo a b).indicator (fun ξ ↦ φ ξ • ContinuousLinearMap.id ℂ X))
      ((‖φ b‖₊ + ⟨∫ t in Icc a b, ‖deriv φ t‖, integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  set D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv φ t‖, integral_nonneg fun _ ↦ norm_nonneg _⟩
    with hD_def
  have hD_coe : (D : ℝ) = ∫ t in Icc a b, ‖deriv φ t‖ := by
    exact congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hD_def
  have hm : StronglyMeasurable (fun z : ℝ × ℝ ↦
      deriv φ z.1 • intervalProjectionSymbol X a z.1 z.2) := by
    exact ((stronglyMeasurable_deriv φ).comp_measurable measurable_fst).smul
      (stronglyMeasurable_intervalProjectionSymbol_uncurry a)
  have hb (t ξ : ℝ) : ‖deriv φ t • intervalProjectionSymbol X a t ξ‖ ≤ ‖deriv φ t‖ := by
    rw [intervalProjectionSymbol_apply]
    split_ifs
    · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)) (norm_nonneg _)) |>.trans_eq (mul_one _)
    · simp
  have hD : ∫⁻ t in Icc a b, (‖deriv φ t‖₊ * C : ℝ≥0) ≤ (D * C : ℝ≥0) := by
    simp only [ENNReal.coe_mul]
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    simp only [← eNorm_eq_nnNorm]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← hD_coe, ENNReal.ofReal_coe_nnreal]
  have hbound := FourierMultiplierBound.integral (μ := volume.restrict (Icc a b)) hp hm
    hi.norm hb (Filter.Eventually.of_forall fun t ↦
      (hI t).smul (deriv φ t)) hD
  have hsum := ((hI b).smul (φ b)).sub hbound hp
  rw [← add_mul] at hsum
  by_cases hab : a ≤ b
  · have hint : IntervalIntegrable (deriv φ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
    exact hsum.congr (Filter.Eventually.of_forall fun ξ ↦
      (indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol hs hφ hd hint ξ).symm)
  · simpa only [Ioo_eq_empty_of_le (le_of_not_ge hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X))

/-- A uniform derivative bound gives the interval length times that bound in the localized
multiplier estimate, allowing a countable exceptional set. The derivative bound need only hold
almost everywhere on the interval; neither function needs control outside it. -/
theorem FourierMultiplierBound.localized_of_deriv_le
    (hI : ∀ t, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv φ t‖ ≤ K) :
    FourierMultiplierBound p
      ((Ioo a b).indicator (fun ξ ↦ φ ξ • ContinuousLinearMap.id ℂ X))
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K hK
  apply (FourierMultiplierBound.localized hI hp hs hφ hd hi).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add (by exact_mod_cast hM)
  have hbound : (∫ t in Icc a b, ‖deriv φ t‖) ≤ (b - a) * K := by
    simpa only [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using
      integral_mono_ae hi.norm (integrableOn_const (C := (K : ℝ))) hK
  exact_mod_cast hbound

end TauCeti
