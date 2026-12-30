/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Convergence
import TauCeti.Analysis.Fourier.Haar.Grid.LogarithmicAverage
import TauCeti.Analysis.Convolution.ShortScale
import TauCeti.MeasureTheory.Integral.IntervalIntegral.ImproperGeometric
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Continuous scale limits of Haar correlations

For a single-depth Haar generator with real coefficients of modulus at most one,
logarithmic integration of its dilated correlation convolutions converges in Bochner
`Lᵖ` and almost everywhere, with independent positive cutoffs. The limit has norm at
most `(log 2) A B` times the input norm, where `A` and `B` are the lower and upper
real-sign martingale bounds. In particular this applies to both the even Haar
autocorrelation and the odd kernel in Petermichl's Hilbert transform representation.

The logarithmic normalization argument comes from the original proof of
`ae_exists_tendsto_integral_hilbertKernel`. Joint dilation-grid convergence supplies
the dyadic endpoints. Cancellation of the correlation controls the missing interval
at zero, and decay of broad convolutions controls the one at infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hp : 1 < p) (ht : p ≠ ∞)
  (hf : MemLp f p volume)

include hk hc hA hB hp ht hf

-- Use a single exceptional set for all integer windows before taking the limit.
omit hp in
private theorem exists_ae_eq_integral_shiftCorrelation_dyadic (hp₁ : 1 ≤ p) :
    ∃ ρ : Measure (Ioi (0 : ℝ) × (ℤ → Fin 2)), IsProbabilityMeasure ρ ∧
      ∀ᵐ x, ∀ m n : ℤ, m ≤ n →
        (∫ t in (2 : ℝ) ^ m..(2 : ℝ) ^ n, t⁻¹ •
          ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x) =
        Real.log 2 • ∫ z, ∑ j ∈ Finset.Ico m n,
          randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ := by
  have hi : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 1 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_inv_iff.mpr (by norm_num [uIcc]))
  let μ := (volume.restrict (Ioc (1 : ℝ) 2)).withDensity (fun r ↦ ENNReal.ofReal r⁻¹)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  let ν : FiniteMeasure (Ioi (0 : ℝ)) := ⟨μ.comap Subtype.val, inferInstance⟩
  let ρ := ν.normalize.toMeasure.prod randomDyadicGridLaw
  have hs : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hr ↦ zero_lt_one.trans hr.1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (1 : ℝ) 2)] fun r ↦ r⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦ inv_nonneg.mpr (hs hr).le
  have hmass : (ν.mass : ℝ) = Real.log 2 := by
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    dsimp only [ν, FiniteMeasure.toMeasure_mk]
    rw [comap_subtypeVal_apply measurableSet_Ioi, image_univ, Subtype.range_val,
      ← measureReal_def]
    have hr : (volume.restrict (Ioc (1 : ℝ) 2)).restrict (Ioi 0) =
        volume.restrict (Ioc 1 2) := by
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_right.mpr hs]
    dsimp only [μ]
    have hnn : 0 ≤ᵐ[(volume.restrict (Ioc (1 : ℝ) 2)).restrict (Ioi 0)] fun r ↦ r⁻¹ := by
      rwa [hr]
    rw [MeasureTheory.measureReal_withDensity_ofReal hnn measurableSet_Ioi.nullMeasurableSet
      measurable_inv.aemeasurable, hr]
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      integral_inv_of_pos zero_lt_one (by norm_num), div_one]
  have hν : μ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) = ν.mass • ν.normalize.toMeasure := by
    simpa only [ν, FiniteMeasure.toMeasure_mk, FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
      congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  refine ⟨ρ, inferInstance, ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ?_⟩
  filter_upwards [ae_integrable_sum_randomHaarShiftGeneration_dilation (ρ := ρ)
    hk hc hA hB ht hf m n] with x hx hmn
  rw [← integral_inv_smul_integral_sum_randomHaarShiftGeneration
    (measurable_of_eq_sum_haarStep hk) (norm_le_of_eq_sum_haarStep hk)
    (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp₁) hmn,
    integral_prod _ hx, ← hmass, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← hν,
    integral_subtype_comap measurableSet_Ioi (fun r ↦ ∫ ω, ∑ j ∈ Finset.Ico m n,
      randomHaarShiftGeneration k f r j ω x ∂randomDyadicGridLaw)]
  dsimp only [μ]
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_right.mpr hs, intervalIntegral.integral_of_le (by norm_num)]
  exact (MeasureTheory.integral_withDensity_ofReal measurable_inv.aemeasurable hpos _).symm

private theorem exists_tendsto_integral_shiftCorrelation_dyadic :
    let S := fun q : ℤ × ℤ ↦ fun x ↦ ∫ t in (2 : ℝ) ^ q.1..(2 : ℝ) ^ q.2, t⁻¹ •
      ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ ENNReal.ofReal (Real.log 2) * ((A * B : ℝ≥0) * eLpNorm f p volume) ∧
      Tendsto (fun q ↦ eLpNorm (S q - g) p volume) (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun q ↦ S q x) (atBot ×ˢ atTop) (𝓝 (g x)) := by
  intro S
  obtain ⟨ρ, hρ, heq⟩ :=
    exists_ae_eq_integral_shiftCorrelation_dyadic hk hc hA hB ht hf hp.le
  obtain ⟨g, -, -, -, hg⟩ :=
    exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration_dilation
      (ρ := ρ) hk hc hA hB hp ht hf
  obtain ⟨hm, hb, hl, ha⟩ :=
    tendsto_eLpNorm_ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation
      hk hc hA hB hp ht hf hg
  have hord : ∀ᶠ q : ℤ × ℤ in atBot ×ˢ atTop, q.1 ≤ q.2 :=
    ((eventually_le_atBot (0 : ℤ)).prod_mk (eventually_ge_atTop (0 : ℤ))).mono
      fun _ h ↦ h.1.trans h.2
  refine ⟨_, hm.const_smul (Real.log 2), ?_, ?_, ?_⟩
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.log_pos (by norm_num))]
    exact mul_le_mul_right hb _
  · have h := ENNReal.Tendsto.const_mul (a := ‖Real.log 2‖ₑ) hl (.inr (by finiteness))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hord] with q hq
    rw [← eLpNorm_const_smul, smul_sub]
    exact eLpNorm_congr_ae (Filter.EventuallyEq.sub
      (heq.mono fun x hx ↦ (hx q.1 q.2 hq).symm) .rfl)
  · filter_upwards [heq, ha] with x hx hax
    exact (hax.const_smul (Real.log 2)).congr' (hord.mono fun q hq ↦ (hx _ _ hq).symm)

/-- **Continuous scale averages of Haar correlations.** For a bounded real Haar block
generator, the logarithmic average of its dilated correlation convolutions converges
in `Lᵖ` and almost everywhere as the lower cutoff tends to zero and the upper cutoff
tends to infinity independently. The operator bound is `(log 2) A B`. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_integral_shiftCorrelation :
    let S := fun u : ℝ × ℝ ↦ fun x ↦ ∫ t in u.1..u.2, t⁻¹ •
      ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ ENNReal.ofReal (Real.log 2) * ((A * B : ℝ≥0) * eLpNorm f p volume) ∧
      Tendsto (fun u ↦ eLpNorm (S u - g) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun u ↦ S u x) (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x)) := by
  intro S
  obtain ⟨g, hg, hb, hLp, hae⟩ :=
    exists_tendsto_integral_shiftCorrelation_dyadic hk hc hA hB hp ht hf
  have hm := measurable_of_eq_sum_haarStep hk
  have hs := support_subset_Ico_of_eq_sum_haarStep hk
  have hM := norm_le_of_eq_sum_haarStep hk
  have hi : Integrable k :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      (Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable (.of_forall hM))
  have hz := integral_shiftCorrelation hi
  refine ⟨g, hg, hb, ?_, ?_⟩
  · have h := Integrable.tendsto_eLpNorm_integral_inv_smul_convolution_iff_geometric_cutoffs
      (integrable_shiftCorrelation hi) hz hp ht hf hg (by norm_num : (1 : ℝ) < 2)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at h
    exact h.mpr hLp
  · have hφ := (stronglyMeasurable_shiftCorrelation hm.stronglyMeasurable).measurable
    have hsup := support_shiftCorrelation_subset hs
    have hcomp := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup
    have hbound := norm_shiftCorrelation_le hM
    have hloc := hf.locallyIntegrable hp.le
    filter_upwards [hae, ae_tendstoUniformlyOn_integral_inv_smul_convolution_nhdsGT_zero
      _ hφ.aestronglyMeasurable hcomp (.of_forall hbound) hz hloc] with x hx hzero
    refine intervalIntegral.tendsto_integral_of_geometric_cutoffs
      (by norm_num : (1 : ℝ) < 2) (fun _ _ ha hb ↦
        intervalIntegrable_inv_smul_convolution hφ hbound hsup ha hb hloc x) hx ?_ ?_
    · simpa only [Module.finrank_self, pow_one, smul_eq_mul] using hzero 2
    · simpa only [Module.finrank_self, pow_one, smul_eq_mul] using
        tendstoUniformlyOn_integral_inv_smul_convolution_atTop _ hφ.aestronglyMeasurable
          hcomp (.of_forall hbound) hf hp.le ht x 2

end TauCeti
