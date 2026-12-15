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

/-!
# Frequency localization of differentiable scalar symbols

A scalar symbol on a bounded interval is the difference of its right endpoint value
and an integral of its derivative against interval projections. Consequently a Hilbert
multiplier bound controls the localized symbol by its endpoint norm plus the integral
of the derivative norm. This is the one-dimensional localization estimate used to remove
smooth Fourier cutoffs from sharp frequency projections.

The fibre can be any complex Banach space, and the exponent can include either endpoint.
Only continuity on the closed interval, differentiability in its interior, and integrability
of the derivative are needed; no behavior outside the interval is prescribed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {a b : ℝ} {φ : ℝ → ℂ}

/-- Integrating the interval projection with variable right endpoint gives the corresponding
primitive of its scalar weight. The lower endpoint is fixed and the frequency is interior. -/
theorem integral_smul_intervalProjectionSymbol {d : ℝ → ℂ} {ξ : ℝ}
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

/-- A differentiable scalar symbol localized to an interval is its right endpoint value
times the interval projection, minus the integral of its derivative times shorter projections.
The formula also holds at the endpoints, where the localized symbol vanishes. -/
theorem indicator_smul_eq_sub_integral_intervalProjectionSymbol
    (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hi : IntervalIntegrable (deriv φ) volume a b) (ξ : ℝ) :
    (Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ξ =
      φ b • intervalProjectionSymbol X a b ξ -
        ∫ t in Icc a b, deriv φ t • intervalProjectionSymbol X a t ξ := by
  by_cases hξ : a < ξ ∧ ξ < b
  · rw [indicator_of_mem hξ, intervalProjectionSymbol_apply, ite_eq_left hξ,
      integral_smul_intervalProjectionSymbol hξ]
    have hsub : Icc ξ b ⊆ Icc a b := Icc_subset_Icc hξ.1.le le_rfl
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.2.le
      (hφ.mono hsub) (fun t ht ↦ (hd t ⟨hξ.1.trans ht.1, ht.2⟩).hasDerivAt)
      (hi.mono_set (by
        rw [uIcc_of_le hξ.2.le, uIcc_of_le (hξ.1.trans hξ.2).le]
        exact hsub))
    rw [hFTC, ← sub_smul]
    congr 1
    abel
  · rw [indicator_of_notMem hξ, intervalProjectionSymbol_apply, ite_eq_right hξ, smul_zero,
      zero_sub, eq_neg_iff_add_eq_zero, zero_add]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hout : ¬(a < ξ ∧ ξ < t) := by
      grind
    simp [intervalProjectionSymbol_apply, hout]

variable {p : ℝ≥0∞} {C : ℝ≥0}

/-- A Hilbert multiplier bound controls an interval-localized scalar symbol by its right
endpoint norm plus the integral of its derivative norm. The estimate includes `p = ∞`. -/
theorem FourierMultiplierBound.localized_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hi : IntegrableOn (deriv φ) (Icc a b)) :
    FourierMultiplierBound p
      ((Ioo a b).indicator (fun ξ ↦ φ ξ • ContinuousLinearMap.id ℂ X))
      ((‖φ b‖₊ + ⟨∫ t in Icc a b, ‖deriv φ t‖, integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  let D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv φ t‖, integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hm : StronglyMeasurable (fun z : ℝ × ℝ ↦
      deriv φ z.1 • intervalProjectionSymbol X a z.1 z.2) := by
    have hproj : StronglyMeasurable (fun z : ℝ × ℝ ↦ intervalProjectionSymbol X a z.1 z.2) := by
      have hs : MeasurableSet {z : ℝ × ℝ | a < z.2 ∧ z.2 < z.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      convert ((stronglyMeasurable_const (b := ContinuousLinearMap.id ℂ X)).indicator hs) using 1
      ext z
      simp only [intervalProjectionSymbol_apply, indicator_apply, mem_ofPred_eq]
    exact ((stronglyMeasurable_deriv φ).comp_measurable measurable_fst).smul hproj
  have hb (t ξ : ℝ) : ‖deriv φ t • intervalProjectionSymbol X a t ξ‖ ≤ ‖deriv φ t‖ := by
    rw [intervalProjectionSymbol_apply]
    split_ifs
    · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)) (norm_nonneg _)) |>.trans_eq (mul_one _)
    · simp
  have hD : ∫⁻ t in Icc a b, (‖deriv φ t‖₊ * C : ℝ≥0) ≤ (D * C : ℝ≥0) := by
    simp only [ENNReal.coe_mul]
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    exact le_of_eq (by
      simp only [← eNorm_eq_nnNorm]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
      exact congrArg (· * (C : ℝ≥0∞)) (ENNReal.ofReal_coe_nnreal (p := D)))
  have hbound := FourierMultiplierBound.integral (μ := volume.restrict (Icc a b)) hp hm
    hi.norm hb (Filter.Eventually.of_forall fun t ↦
      (h.intervalProjection_of_hilbert hp a t).smul (deriv φ t)) hD
  have hsum := ((h.intervalProjection_of_hilbert hp a b).smul (φ b)).sub hbound hp
  rw [← add_mul] at hsum
  by_cases hab : a ≤ b
  · have hint : IntervalIntegrable (deriv φ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
    exact hsum.congr (Filter.Eventually.of_forall fun ξ ↦
      (indicator_smul_eq_sub_integral_intervalProjectionSymbol hφ hd hint ξ).symm)
  · simpa only [Ioo_eq_empty_of_le (le_of_not_ge hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X))

/-- A uniform derivative bound gives the interval length times that bound in the localized
multiplier estimate. Neither the symbol nor its derivative needs control off the interval. -/
theorem FourierMultiplierBound.localized_of_hilbert_of_deriv_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K) :
    FourierMultiplierBound p
      ((Ioo a b).indicator (fun ξ ↦ φ ξ • ContinuousLinearMap.id ℂ X))
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  apply (h.localized_of_hilbert hp hφ hd hi).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add (by exact_mod_cast hM)
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun t ↦ ‖deriv φ t‖)
      (measure_Icc_lt_top (μ := volume)) (fun t ht ↦ by simpa using hK t ht)
  have hn : 0 ≤ ∫ t in Icc a b, ‖deriv φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  exact_mod_cast (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hab), mul_comm] using hb :
        (∫ t in Icc a b, ‖deriv φ t‖) ≤ (b - a) * K)

end TauCeti
