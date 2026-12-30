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

/-!
# Continuous scale limits of Haar correlations

For `1 < p < ∞` and a single-depth Haar generator with real coefficients of modulus at
most one, logarithmic integration of its dilated correlation convolutions converges in
Bochner `Lᵖ` and almost everywhere, with independent positive cutoffs. The limit has norm at
most `(log 2) A B` times the input norm, where `A` and `B` are the lower and upper
real-sign martingale bounds. In particular this applies to both the even Haar
autocorrelation and the odd kernel in Petermichl's Hilbert transform representation.

The measure `dr/r` on `(1, 2]` has mass `log 2`. Normalizing it to a probability
measure lets us apply joint dilation-grid convergence at dyadic endpoints.
Cancellation of the correlation controls the missing interval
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

omit [CompleteSpace X] in
private theorem exists_isProbabilityMeasure_integral_inv_smul_eq_log_two_smul :
    ∃ ν : Measure (Ioi (0 : ℝ)), IsProbabilityMeasure ν ∧
      ∀ F : ℝ → X, (∫ r in (1 : ℝ)..2, r⁻¹ • F r) = Real.log 2 • ∫ r, F r ∂ν := by
  let w := fun r : ℝ ↦ (Real.log 2)⁻¹ * r⁻¹
  let μ := (volume.restrict (Ioc (1 : ℝ) 2)).withDensity fun r ↦ ENNReal.ofReal (w r)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : ∀ᵐ r ∂volume.restrict (Ioc (1 : ℝ) 2), r ∈ Ioi 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦ zero_lt_one.trans hr.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (1 : ℝ) 2)] w :=
    hpos.mono fun _ hr ↦ mul_nonneg (inv_nonneg.mpr hlog.le) (inv_nonneg.mpr (mem_Ioi.mp hr).le)
  have hw : ∫ r in Ioc (1 : ℝ) 2, w r = 1 := by
    dsimp only [w]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num),
      integral_inv_of_pos zero_lt_one (by norm_num), div_one, inv_mul_cancel₀ hlog.ne']
  have : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_withDensity_ofReal hnn hw
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioi 0 := (withDensity_absolutelyContinuous _ _).ae_le hpos
  refine ⟨μ.comap Subtype.val, ?_, fun F ↦ ?_⟩
  · apply (MeasurableEmbedding.subtypeVal measurableSet_Ioi).isProbabilityMeasure_comap
    simpa only [Subtype.range_val] using hμ
  · rw [integral_subtype_comap measurableSet_Ioi F, Measure.restrict_eq_self_of_ae_mem hμ,
      intervalIntegral.integral_of_le (by norm_num)]
    have hm : Measurable w := measurable_const.mul measurable_inv
    rw [MeasureTheory.integral_withDensity_ofReal hm.aemeasurable hnn]
    simp only [w, mul_smul, integral_smul, smul_inv_smul₀ hlog.ne']

include hk hc hA hB hp ht hf

-- Use a single exceptional set for all integer windows before taking the limit.
omit hp in
private theorem exists_ae_eq_integral_inv_smul_convolution_shiftCorrelation_dyadic
    (hp₁ : 1 ≤ p) :
    ∃ ρ : Measure (Ioi (0 : ℝ) × (ℤ → Fin 2)), IsProbabilityMeasure ρ ∧
      ∀ᵐ x, ∀ m n : ℤ, m ≤ n →
        (∫ t in (2 : ℝ) ^ m..(2 : ℝ) ^ n, t⁻¹ •
          ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x) =
        Real.log 2 • ∫ z, ∑ j ∈ Finset.Ico m n,
          randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ := by
  obtain ⟨ν, hν, havg⟩ :=
    exists_isProbabilityMeasure_integral_inv_smul_eq_log_two_smul (X := X)
  let ρ := ν.prod randomDyadicGridLaw
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  refine ⟨ρ, inferInstance, ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ?_⟩
  filter_upwards [ae_integrable_sum_randomHaarShiftGeneration_dilation (ρ := ρ)
    hk hc hA hB ht hf m n] with x hx hmn
  rw [← integral_inv_smul_integral_sum_randomHaarShiftGeneration
    (measurable_of_eq_sum_haarStep hk) (norm_le_of_eq_sum_haarStep hk)
    (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp₁) hmn,
    havg, integral_prod _ hx]

private theorem exists_tendsto_integral_inv_smul_convolution_shiftCorrelation_dyadic :
    let S := fun q : ℤ × ℤ ↦ fun x ↦ ∫ t in (2 : ℝ) ^ q.1..(2 : ℝ) ^ q.2, t⁻¹ •
      ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ ENNReal.ofReal (Real.log 2) * ((A * B : ℝ≥0) * eLpNorm f p volume) ∧
      Tendsto (fun q ↦ eLpNorm (S q - g) p volume) (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun q ↦ S q x) (atBot ×ˢ atTop) (𝓝 (g x)) := by
  intro S
  obtain ⟨ρ, hρ, heq⟩ :=
    exists_ae_eq_integral_inv_smul_convolution_shiftCorrelation_dyadic
      hk hc hA hB ht hf hp.le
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

/-- **Continuous scale averages of Haar correlations.** Let the generator be a single-depth
real Haar combination with coefficients of modulus at most one. For an `Lᵖ` input with
`1 < p < ∞`, the logarithmic average of its dilated correlation convolutions converges in
`Lᵖ` and almost everywhere as the lower cutoff tends to zero and the upper cutoff tends to
infinity independently. The limit has norm at most `(log 2) A B` times the input norm,
where `A` and `B` are lower and upper real-sign randomized martingale bounds. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_integral_inv_smul_convolution_shiftCorrelation :
    let S := fun u : ℝ × ℝ ↦ fun x ↦ ∫ t in u.1..u.2, t⁻¹ •
      ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆ f) x
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ ENNReal.ofReal (Real.log 2) * ((A * B : ℝ≥0) * eLpNorm f p volume) ∧
      Tendsto (fun u ↦ eLpNorm (S u - g) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun u ↦ S u x) (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x)) := by
  intro S
  obtain ⟨g, hg, hb, hLp, hae⟩ :=
    exists_tendsto_integral_inv_smul_convolution_shiftCorrelation_dyadic hk hc hA hB hp ht hf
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
