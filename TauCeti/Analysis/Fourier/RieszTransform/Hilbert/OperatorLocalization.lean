/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Fourier.Multiplier.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Interval localization of operator-valued Fourier symbols

An operator-valued symbol localized to an interval is its right endpoint value times
the interval projection, minus the integral of its derivative times shorter projections.
The projections may act on either the input or the output space. Thus interval projection
bounds on either space give a multiplier bound, and having both bounds gives their minimum.
The cost of the symbol is its endpoint norm plus the integral of its derivative norm.

These are full inverse-Fourier-core estimates for arbitrary complex Banach fibres and
`1 ≤ p ≤ ∞`. The symbol need only be continuous on the closed interval, differentiable
in its interior outside a countable set, and have integrable operator-norm derivative.
No regularity or bound outside the interval is needed. This is the operator-valued localization
used when expressing piecewise smooth frequency cutoffs through sharp interval projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5, localization argument in the proof of Theorem 5.3.18.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {a b : ℝ} {s : Set ℝ} {m : ℝ → X →L[ℂ] Y} {p : ℝ≥0∞} {C : ℝ≥0}

private theorem localized_operator_aux
    (hI : ∀ t ∈ Icc a b, ∀ A : X →L[ℂ] Y,
      FourierMultiplierBound p ((Ioo a t).indicator (fun _ ↦ A)) (‖A‖₊ * C))
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  by_cases hab : a ≤ b
  swap
  · simpa only [Ioo_eq_empty_of_le (le_of_not_ge hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := Y))
  let D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv m t‖,
    integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hmeas : StronglyMeasurable (fun z : ℝ × ℝ ↦
      (Ioo a z.1).indicator (fun _ ↦ deriv m z.1) z.2) := by
    have hs : MeasurableSet {z : ℝ × ℝ | a < z.2 ∧ z.2 < z.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    convert ((stronglyMeasurable_deriv m).comp_measurable measurable_fst).indicator
      hs using 1
    ext z
    simp only [indicator, mem_Ioo, mem_ofPred_eq, Function.comp_apply]
  have hb (t ξ : ℝ) : ‖(Ioo a t).indicator (fun _ ↦ deriv m t) ξ‖ ≤ ‖deriv m t‖ :=
    norm_indicator_le_norm_self _ _
  have hD : ∫⁻ t in Icc a b, (‖deriv m t‖₊ * C : ℝ≥0) ≤ (D * C : ℝ≥0) := by
    simp only [ENNReal.coe_mul]
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    simp only [← eNorm_eq_nnNorm]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    have hcoe : (D : ℝ) = ∫ t in Icc a b, ‖deriv m t‖ := rfl
    rw [← hcoe, ENNReal.ofReal_coe_nnreal]
  have hbound := FourierMultiplierBound.integral (μ := volume.restrict (Icc a b)) hp
    hmeas hi.norm hb ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      hI t ht (deriv m t)) hD
  have hsum := (hI b ⟨hab, le_rfl⟩ (m b)).sub hbound hp
  rw [← add_mul] at hsum
  exact hsum.congr (.of_forall fun ξ ↦
    (indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable hs hm
      (fun t ht ↦ (hd t ht).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi) ξ).symm)

/-- Interval projections on the input space control an operator-valued symbol by its
endpoint norm plus the integral of its derivative norm. Differentiability may fail on a
countable set, and the exponent may be infinite. -/
theorem FourierMultiplierBound.localized_operator
    (hI : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  apply localized_operator_aux (C := C) ?_ hp hs hm hd hi
  intro t ht A
  convert (A.fourierMultiplierBound_const (V := ℝ)).comp (hI t ht) using 1
  ext ξ
  by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]

/-- Interval projections on the output space give the same operator-valued localization
estimate. This needs no interval-projection bound on the input space. -/
theorem FourierMultiplierBound.localized_operator_of_codomain
    (hI : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol Y a t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  apply localized_operator_aux (C := C) ?_ hp hs hm hd hi
  intro t ht A
  have h := (hI t ht).comp (A.fourierMultiplierBound_const (V := ℝ))
  rw [mul_comm] at h
  convert h using 1
  ext ξ
  by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]

/-- Bounds on both spaces give the smaller interval-projection constant in the localized
operator-valued multiplier estimate. -/
theorem FourierMultiplierBound.localized_operator_min {CX CY : ℝ≥0}
    (hX : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol X a t) CX)
    (hY : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol Y a t) CY)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * min CX CY) := by
  rcases le_total CX CY with h | h
  · rw [min_eq_left h]
    exact FourierMultiplierBound.localized_operator hX hp hs hm hd hi
  · rw [min_eq_right h]
    exact FourierMultiplierBound.localized_operator_of_codomain hY hp hs hm hd hi

/-- A bounded operator-valued derivative on an interval gives its length times that bound.
Hilbert multiplier bounds on the two spaces enter through their minimum. The symbol may
have countably many nondifferentiability points, and the derivative bound is only
almost everywhere. -/
theorem FourierMultiplierBound.localized_operator_of_hilbert {CX CY M K : ℝ≥0}
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) CX)
    (hY : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) CY)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ‖m b‖ ≤ M) (hK : ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * min CX CY) := by
  have hi : IntegrableOn (deriv m) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv m _) K hK
  apply (FourierMultiplierBound.localized_operator_min
    (fun t _ ↦ hX.intervalProjection_of_hilbert hp a t)
    (fun t _ ↦ hY.intervalProjection_of_hilbert hp a t) hp hs hm hd hi).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add (by exact_mod_cast hM)
  have hbound : (∫ t in Icc a b, ‖deriv m t‖) ≤ (b - a) * K := by
    simpa only [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using
      integral_mono_ae hi.norm (integrableOn_const (C := (K : ℝ))) hK
  exact_mod_cast hbound

end TauCeti
