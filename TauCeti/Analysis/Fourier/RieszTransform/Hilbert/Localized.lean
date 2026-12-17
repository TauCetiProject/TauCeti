/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Fourier.Multiplier.Integral
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging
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
of the derivative are needed; no behavior outside the interval is prescribed. Independently
translated and dilated copies of a cutoff with bounded derivative satisfy a uniform randomized
estimate, including for negative dilations and overlapping frequency bands.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {a b : ℝ} {φ : ℝ → ℂ}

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

/-- A differentiable scalar symbol localized to an interval is its right endpoint value
times the interval projection, minus the integral of its derivative times shorter projections.
The formula also holds at the endpoints, where the localized symbol vanishes. -/
theorem indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol
    (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hi : IntervalIntegrable (deriv φ) volume a b) (ξ : ℝ) :
    (Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ξ =
      φ b • intervalProjectionSymbol X a b ξ -
        ∫ t in Icc a b, deriv φ t • intervalProjectionSymbol X a t ξ := by
  by_cases hξ : a < ξ ∧ ξ < b
  · rw [indicator_of_mem hξ, intervalProjectionSymbol_apply, ite_eq_left hξ,
      setIntegral_smul_intervalProjectionSymbol hξ]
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

/-- Uniform interval-projection bounds control an interval-localized scalar symbol by its
right endpoint norm plus the integral of its derivative norm. The estimate includes `p = ∞`. -/
theorem FourierMultiplierBound.localized
    (hI : ∀ t, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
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
      (indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol hφ hd hint ξ).symm)
  · simpa only [Ioo_eq_empty_of_le (le_of_not_ge hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X))

/-- A uniform derivative bound gives the interval length times that bound in the localized
multiplier estimate. Neither the symbol nor its derivative needs control off the interval. -/
theorem FourierMultiplierBound.localized_of_deriv_le
    (hI : ∀ t, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K) :
    FourierMultiplierBound p
      ((Ioo a b).indicator (fun ξ ↦ φ ξ • ContinuousLinearMap.id ℂ X))
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  apply (FourierMultiplierBound.localized hI hp hφ hd hi).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add (by exact_mod_cast hM)
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun t ↦ ‖deriv φ t‖)
      (measure_Icc_lt_top (μ := volume)) (fun t ht ↦ by simpa using hK t ht)
  have hn : 0 ≤ ∫ t in Icc a b, ‖deriv φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hbound : (∫ t in Icc a b, ‖deriv φ t‖) ≤ (b - a) * K := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hab), mul_comm] using hb
  exact_mod_cast hbound

omit [CompleteSpace X] in
private theorem stronglyMeasurable_affine_localization_integrand (φ : ℝ → ℂ)
    (a u r : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ ↦ deriv φ z.1 •
      intervalProjectionSymbol X a z.1 ((z.2 - u) / r)) := by
  exact ((stronglyMeasurable_deriv φ).comp_measurable measurable_fst).smul
    ((stronglyMeasurable_intervalProjectionSymbol_uncurry a).comp_measurable
      (measurable_fst.prodMk ((measurable_snd.sub_const u).div_const r)))

omit [CompleteSpace X] in
private theorem norm_affine_localization_integrand_le (φ : ℝ → ℂ)
    (a u r t ξ : ℝ) :
    ‖deriv φ t • intervalProjectionSymbol X a t ((ξ - u) / r)‖ ≤ ‖deriv φ t‖ := by
  rw [norm_smul, intervalProjectionSymbol_apply]
  split_ifs
  · simpa using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)) (norm_nonneg (deriv φ t))
  · simp

private theorem fourierInv_localized_affine_eq (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hab : a ≤ b) (hi : IntegrableOn (deriv φ) (Icc a b))
    (u r : ℝ) (hr : r ≠ 0) {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator
      (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ((ξ - u) / r)) (g ξ)) =
      φ b • 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) -
        𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
          deriv φ t • intervalProjectionSymbol X a t ((ξ - u) / r)) (g ξ)) := by
  have hm := stronglyMeasurable_affine_localization_integrand (X := X) φ a u r
  have hb := norm_affine_localization_integrand_le (X := X) φ a u r
  have hI := isFourierSymbol_integral (ν := (volume : Measure ℝ)) hm hi.norm hb
  have hP : Integrable (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) := by
    simp_rw [intervalProjectionSymbol_comp_sub_div a b u r _ hr]
    exact (isFourierSymbol_intervalProjectionSymbol _ _).integrable_apply hg
  have heq : (fun ξ ↦ ((Ioo a b).indicator
      (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ((ξ - u) / r)) (g ξ)) =
      φ b • (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) -
        (fun ξ ↦ (∫ t in Icc a b,
          deriv φ t • intervalProjectionSymbol X a t ((ξ - u) / r)) (g ξ)) := by
    ext ξ
    rw [indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol hφ hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)]
    simp only [FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply]
  rw [heq, (hP.smul (φ b)).fourierInv_sub (hI.integrable_apply hg),
    Real.fourierInv_const_smul]

/-- Independently translated and nontrivially dilated copies of one scalar cutoff have a
common randomized bound. On a reference interval the cost is the endpoint bound plus the
interval length times the derivative bound, multiplied by the Hilbert multiplier constant.
The intervals may overlap and the dilations may have either sign. The estimate holds on the
full inverse Fourier core for every `1 ≤ p ≤ ∞`. -/
theorem FourierMultiplierBound.randomized_localized_affine_le
    {ι : Type*} [Fintype ι]
    {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K)
    (u r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
        ((ξ - u i) / r i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      ((M + Real.toNNReal (b - a) * K) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  let L : ℝ≥0 := Real.toNNReal (b - a)
  let A (i : ι) (t : ℝ) := if 0 < r i then u i + r i * a else u i + r i * t
  let B (i : ι) (t : ℝ) := if 0 < r i then u i + r i * t else u i + r i * a
  let F (z : ℝ × (ι → Circle)) :=
    ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (A i b) (B i b) ξ (g i ξ)) z.1
  let G (z : ℝ × (ι → Circle)) := ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
    (∫ t in Icc a b, deriv φ t • intervalProjectionSymbol X (A i t) (B i t) ξ) (g i ξ)) z.1
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  have heq : (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
        ((ξ - u i) / r i)) (g i ξ)) z.1) = φ b • F - G := by
    ext z
    simp only [fourierInv_localized_affine_eq hφ hd hab hi _ _ (hr _) (hg _),
      intervalProjectionSymbol_comp_sub_div _ _ _ _ _ (hr _), Pi.sub_apply, Pi.smul_apply,
      smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm _ (φ b), F, G, A, B]
  have hF := h.randomized_intervalProjection_le (ν := ν) hp (fun i ↦ A i b)
    (fun i ↦ B i b) g hg hgp
  have hG := h.randomized_integral_intervalProjection_le (μ := volume.restrict (Icc a b))
    (ν := ν) hp A B (fun i ↦ by dsimp [A]; split_ifs <;> fun_prop)
    (fun i ↦ by dsimp [B]; split_ifs <;> fun_prop) (fun _ ↦ deriv φ)
    (fun _ ↦ measurable_deriv φ) (fun _ ↦ K) (integrable_const _)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht _ ↦ hK t ht) g hg hgp
  have hnorm : ‖φ b‖ₑ ≤ (M : ℝ≥0∞) := by exact_mod_cast hM
  rw [heq]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_const_smul]
  have hmass : (∫⁻ _ in Icc a b, (K : ℝ≥0∞)) =
      (L : ℝ≥0∞) * (K : ℝ≥0∞) := by
    have hlen : ENNReal.ofReal (b - a) = (L : ℝ≥0∞) := by
      simp only [L, ENNReal.ofNNReal_toNNReal]
    simp [Real.volume_Icc, hlen, mul_comm]
  rw [hmass] at hG
  calc
    _ ≤ (M : ℝ≥0∞) * (C * eLpNorm
          (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν))) +
        (C : ℝ≥0∞) * ((L : ℝ≥0∞) * K) * eLpNorm
          (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
      exact add_le_add (mul_le_mul' hnorm hF) hG
    _ = _ := by simp only [L, ENNReal.coe_mul, ENNReal.coe_add]; ring

end TauCeti
