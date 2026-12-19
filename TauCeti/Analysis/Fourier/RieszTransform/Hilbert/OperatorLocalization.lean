/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Fourier.Multiplier.Integral
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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
A shared affine localization estimate combines endpoint and derivative-projection bounds for
randomized sums with any phase law, including at the infinite exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5, localization argument in the proof of Theorem 5.3.18.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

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
    simpa [Real.volume_real_Icc_of_le hab] using
      integral_mono_ae hi.norm (integrableOn_const (C := (K : ℝ))) hK
  exact_mod_cast hbound

omit [CompleteSpace X] in
private theorem fourierInv_affine_operator_cutoff_eq
    {a b c d : ℝ} {m m' : ℝ → X →L[ℂ] Y} (hc : c ≠ 0) (hs : s.Countable)
    (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, HasDerivAt m (m' t) t)
    (hi : IntegrableOn m' (Icc a b))
    {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      𝓕⁻ (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
  have hid (ξ : ℝ) : (Ioo a b).indicator m ξ =
      (m b).comp (intervalProjectionSymbol X a b ξ) -
        ∫ t in Icc a b, (m' t).comp (intervalProjectionSymbol X a t ξ) := by
    have hstep (A : X →L[ℂ] Y) (t : ℝ) :
        (Ioo a t).indicator (fun _ ↦ A) ξ = A.comp (intervalProjectionSymbol X a t ξ) := by
      by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]
    by_cases hab : a ≤ b
    · simpa only [hstep] using
        indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable hs hm hd
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi) ξ
    · rw [intervalProjectionSymbol_eq_zero (le_of_not_ge hab)]
      simp [Ioo_eq_empty_of_le (le_of_not_ge hab), Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  have hsym : IsFourierSymbol volume ((Ioo a b).indicator m) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
    refine isFourierSymbol_iff.mpr ⟨⟨max D 0, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
    · by_cases hξ : ξ ∈ Ioo a b
      · simpa only [indicator_of_mem hξ] using
          (hD ξ (Ioo_subset_Icc_self hξ)).trans (le_max_left D 0)
      · simp only [indicator_of_notMem hξ, norm_zero, le_max_iff, le_refl, or_true]
    · exact
        ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          ((hm.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo)).apply_continuousLinearMap x
  have hq : QuasiMeasurePreserving (fun ξ : ℝ ↦ c * ξ + d) volume volume := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (measurePreserving_add_right (volume : Measure ℝ) d).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hc)
  have hlocal := (hsym.comp_quasiMeasurePreserving hq).integrable_apply hg
  simp only [Function.comp_def] at hlocal
  have hproj : Integrable (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) := by
    simp_rw [intervalProjectionSymbol_comp_affine a b c d _ hc]
    exact (m b).integrable_comp
      ((isFourierSymbol_intervalProjectionSymbol (X := X) _ _).integrable_apply hg)
  have hint : Integrable (fun ξ ↦ (∫ t in Icc a b,
      (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    apply (hproj.sub hlocal).congr
    exact .of_forall fun ξ ↦ by
      simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
      abel
  have heq : (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      (fun ξ ↦ (∫ t in Icc a b,
        (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    ext ξ
    simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
  rw [heq, hproj.fourierInv_sub hint]

omit [CompleteSpace X] in
/-- Endpoint and derivative-projection estimates combine to bound affine localized symbols.
The derivative may be specified explicitly for either scalar or operator-valued cutoffs,
and may fail to exist on a countable set.
Continuity on the closed interval provides Fourier integrability after the affine change.
The exponent may be infinite and the phase law may be arbitrary. -/
theorem eLpNorm_sum_fourierInv_affine_operator_cutoff_le_of_bounds
    {ι : Type*} [Fintype ι] {ρ : Measure (ι → Circle)}
    (hp : 1 ≤ p) (hs : s.Countable) (m m' : ι → ℝ → X →L[ℂ] Y)
    (hm : ∀ i, ContinuousOn (m i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b \ s → HasDerivAt (m i) (m' i t) t)
    (hi : ∀ i, IntegrableOn (m' i) (Icc a b))
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i)) {P Q : ℝ≥0∞}
    (hproj : eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ m i b (intervalProjectionSymbol X a b (c i * ξ + d i) (g i ξ))) z.1)
      p (volume.prod ρ) ≤ P)
    (havg : eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (m' i t).comp (intervalProjectionSymbol X a t (c i * ξ + d i))) (g i ξ)) z.1)
      p (volume.prod ρ) ≤ Q) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1)
      p (volume.prod ρ) ≤ P + Q := by
  simp_rw [fourierInv_affine_operator_cutoff_eq (hc _) hs (hm _) (hd _) (hi _) (hg _),
    Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact (eLpNorm_sub_le hp).trans (add_le_add hproj havg)

end TauCeti
