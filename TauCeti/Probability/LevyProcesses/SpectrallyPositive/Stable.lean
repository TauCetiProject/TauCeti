/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LogLaplace
public import TauCeti.Probability.LevyProcesses.CadlagLaw
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.InfinitelyDivisible.Uniqueness
import TauCeti.Probability.LevyProcesses.LogLaplace
import TauCeti.Probability.LevyProcesses.Scaling
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.LevyProcesses.Subordinator

/-!
# Spectrally positive stable Lévy processes

We normalize the process by `log E exp (-s X₁) = s ^ α` for `s ≥ 0`. For `1 < α ≤ 2`,
this fixes the scale and location in Nolan's `S₀` parametrization and determines a unique
law on the Skorokhod space. At `α = 2` the normalization gives Brownian motion with
variance parameter two.

* `TauCeti.isStableSpectrallyPositive_iff` characterizes the process among Lévy processes
  by the law of `X₁`. The Lévy measure is supported on the positive half-line, while
  the marginal itself has full support.
* `TauCeti.IsStableSpectrallyPositive.map_scale` gives self-similarity of the path law.
* `TauCeti.IsStableSpectrallyPositive.map_eq_withDensity` identifies the densities used
  in first-passage and bridge formulas.
* `TauCeti.existsUnique_isStableSpectrallyPositive` gives the canonical path law.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), §2.1, p. 546, (6)–(7).
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, §VIII.4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

open Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ}

/-- A spectrally positive Lévy process with Laplace exponent `s ↦ s ^ α`.
The stable range `1 < α ≤ 2` is specified separately. -/
structure IsStableSpectrallyPositive (α : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The process has no negative jumps and is not a subordinator. -/
  isSpectrallyPositive : IsSpectrallyPositive X P
  /-- The Laplace exponent at time one fixes the normalization. -/
  logLaplace_eq : ∀ s : ℝ, 0 ≤ s → logLaplace (P.map (X 1)) s = s ^ α

/-- A Lévy process whose marginal at time one has full positive skewness, positive scale and
index at least one is spectrally positive, for any location parameter. -/
theorem IsLevyProcess.isSpectrallyPositive_of_map_one_eq_stableMeasure
    (hX : IsLevyProcess X P) (hα : α ∈ Icc 1 2) {s : ℝ≥0} (hs : 0 < s) {m : ℝ}
    (h : P.map (X 1) = stableMeasure α 1 s m) : IsSpectrallyPositive X P where
  isLevyProcess := hX
  ae_leftLim_le := by
    obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
    rw [hX.ae_forall_leftLim_le_iff hT]
    rw [h] at hT
    have hpos : ∀ᵐ x ∂stableLevyMeasure α 1, 0 ≤ x := by
      simpa using ae_mul_nonpos_stableLevyMeasure (α := α) (t := -1) abs_one (by norm_num)
    have hzero : stableLevyMeasure α 1 (Iio 0) = 0 := by simpa [ae_iff, Iio_def] using hpos
    rw [hT.levyMeasure_of_stableMeasure, smul_apply, hzero, smul_zero]
  not_ae_monotone := by
    rw [hX.ae_monotone_iff_map_eval_Iio_zero_eq_zero one_ne_zero, h]
    have hmem : (-1 : ℝ) ∈ (stableMeasure α 1 s m).support := by
      rw [support_stableMeasure_of_one_le hα (by simp) hs]
      exact mem_univ _
    exact ((Measure.mem_support_iff_forall _).mp hmem _ (Iio_mem_nhds neg_one_lt_zero)).ne'

/-- **The law at time one.** For a Lévy process, the normalized stable marginal implies
spectral positivity as well as the Laplace exponent formula. -/
theorem isStableSpectrallyPositive_iff (hα : α ∈ Ioc 1 2) (hX : IsLevyProcess X P) :
    IsStableSpectrallyPositive α X P ↔
      P.map (X 1) = stableMeasure α 1 (stableScale α) (stableLocation α) := by
  have := (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable 1)).2 hX.isProbabilityMeasure
  refine ⟨fun h ↦ (eq_stableMeasure_iff_logLaplace hα).2 fun s hs ↦ h.logLaplace_eq s hs.le,
    fun h ↦ ⟨hX.isSpectrallyPositive_of_map_one_eq_stableMeasure
      (Ioc_subset_Icc_self hα) (stableScale_pos hα) h, ?_⟩⟩
  intro s hs
  rw [h, logLaplace_def, cgf_id_stableMeasure_stableScale hα hs]

namespace IsStableSpectrallyPositive

/-- Below index two the triplet of the time-one law has no Gaussian component. -/
theorem gaussVar_eq_zero (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioo 1 2)
    {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map (X 1)) T) : T.gaussVar = 0 := by
  have h := Ioo_subset_Ioc_self hα
  rw [(isStableSpectrallyPositive_iff h hX.isSpectrallyPositive.isLevyProcess).1 hX] at hT
  rw [hT.unique (hasLevyTriplet_stableMeasure ⟨zero_lt_one.trans hα.1, hα.2⟩ (by simp)
    (stableScale_pos h).ne' _), LevyTriplet.mapAffine_gaussVar,
    stableLevyTriplet_gaussVar, mul_zero]

/-- The Laplace exponent at time `t` is `s ↦ t s ^ α`. -/
theorem logLaplace_map (hX : IsStableSpectrallyPositive α X P) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    logLaplace (P.map (X t)) s = t * s ^ α := by
  have hL := hX.isSpectrallyPositive.isLevyProcess
  obtain ⟨T, hT⟩ := hL.exists_hasLevyTriplet
  have hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
    have h := (hL.ae_forall_leftLim_le_iff hT).1 hX.isSpectrallyPositive.ae_leftLim_le
    simpa [ae_iff, Iio_def] using h
  rw [hL.logLaplace_map hT hν t hs, ← hT.logLaplace_eq hν hs, hX.logLaplace_eq s hs]

/-- At positive times the rescaled marginal `t ^ (-1 / α) X_t` has the law of `X₁`. -/
theorem map_const_mul (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioc 1 2)
    {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ (t : ℝ) ^ (-1 / α) * X t ω) = P.map (X 1) := by
  have hL := hX.isSpectrallyPositive.isLevyProcess
  have hm := (hL.measurable t).const_mul ((t : ℝ) ^ (-1 / α))
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hL.isProbabilityMeasure
  rw [(isStableSpectrallyPositive_iff hα hL).1 hX, eq_stableMeasure_iff_logLaplace hα]
  intro s hs
  have ht' := NNReal.coe_pos.2 ht
  have hscale : logLaplace (P.map (fun ω ↦ (t : ℝ) ^ (-1 / α) * X t ω)) s =
      logLaplace (P.map (X t)) ((t : ℝ) ^ (-1 / α) * s) := by
    rw [logLaplace_eq_log_mgf, logLaplace_eq_log_mgf, mgf_id_map hm.aemeasurable,
      mgf_id_map (hL.aemeasurable t), mgf_const_mul, mul_neg]
  have hpow : ((t : ℝ) ^ (-1 / α)) ^ α = (t : ℝ)⁻¹ := by
    rw [neg_div, one_div, Real.rpow_neg_eq_inv_rpow,
      Real.rpow_inv_rpow (by positivity) (zero_lt_one.trans hα.1).ne']
  rw [hscale, hX.logLaplace_map t (by positivity), Real.mul_rpow (by positivity) hs.le,
    hpow, mul_inv_cancel_left₀ ht'.ne']

/-- **Self-similarity.** For `c > 0`, the rescaled process `c ^ (-1 / α) X_{ct}` and `X`
have the same law on the product space of all paths. -/
theorem map_scale (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioc 1 2)
    {c : ℝ≥0} (hc : 0 < c) :
    P.map (fun ω t ↦ (c : ℝ) ^ (-1 / α) * X (c * t) ω) = P.map (fun ω t ↦ X t ω) :=
  hX.isSpectrallyPositive.isLevyProcess.map_path_scale (hX.map_const_mul hα hc)

/-- The marginal at time `t` is Nolan's stable law with both scale and location
multiplied by `t ^ (1 / α)`. -/
theorem map_eq_stableMeasure (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioc 1 2)
    (t : ℝ≥0) :
    P.map (X t) = stableMeasure α 1 (Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α)
      ((t : ℝ) ^ α⁻¹ * stableLocation α) := by
  have hL := hX.isSpectrallyPositive.isLevyProcess
  rcases eq_zero_or_pos t with rfl | ht
  · have hα0 := zero_lt_one.trans hα.1
    simp [hL.map_eval_zero, Real.zero_rpow (inv_ne_zero hα0.ne'),
      stableMeasure_zero_scale ⟨hα0, hα.2⟩]
  have ht' := Real.rpow_pos_of_pos (NNReal.coe_pos.2 ht) α⁻¹
  have h := congrArg (Measure.map (fun x ↦ 0 + (t : ℝ) ^ α⁻¹ * x))
    ((hX.map_const_mul hα ht).trans ((isStableSpectrallyPositive_iff hα hL).1 hX))
  rw [Measure.map_map (by fun_prop) ((hL.measurable t).const_mul _),
    stableMeasure_map_affine (.inl ht'.ne'), Real.sign_of_pos ht',
    ← Real.toNNReal_eq_nnNorm_of_nonneg ht'.le] at h
  simpa only [Function.comp_def, zero_add, one_mul, neg_div, one_div, Real.rpow_neg t.coe_nonneg,
    mul_inv_cancel_left₀ ht'.ne'] using h

/-- **Stable transition density from zero.** For `t > 0` the law of `X_t` has density
`p_t(y) = t ^ (-1 / α) p₁(t ^ (-1 / α) y)` with respect to Lebesgue measure. -/
theorem map_eq_withDensity (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioc 1 2)
    {t : ℝ≥0} (ht : 0 < t) :
    P.map (X t) = volume.withDensity fun y ↦ ENNReal.ofReal (stableDensity α t y) := by
  have hpos := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (NNReal.coe_pos.2 ht) α⁻¹)
  rw [hX.map_eq_stableMeasure hα t,
    stableMeasure_eq_withDensity_ofReal _ _ (mul_pos hpos (stableScale_pos hα))]
  congr 1
  funext y
  simpa using congrArg ENNReal.ofReal (stablePDFReal_rpow_inv_mul_stableScale t.coe_nonneg α 0 y)

end IsStableSpectrallyPositive

/-- **Existence and uniqueness on path space.** Exactly one law on real càdlàg paths makes
the coordinate process spectrally positive stable with Laplace exponent `s ↦ s ^ α`. -/
theorem existsUnique_isStableSpectrallyPositive (hα : α ∈ Ioc 1 2) :
    ∃! Q : Measure (Cadlag ℝ), IsStableSpectrallyPositive α (fun t x ↦ x t) Q := by
  have h := isStableLawWithIndex_stableMeasure (α := α) ⟨zero_lt_one.trans hα.1, hα.2⟩
    (β := 1) (by simp) (stableScale_pos hα) (stableLocation α)
  obtain ⟨Q, ⟨hQ, h1⟩, hu⟩ := h.isStableLaw.isInfinitelyDivisible.existsUnique_levyLaw
  refine ⟨Q, (isStableSpectrallyPositive_iff hα hQ).2 h1, fun R hR ↦ hu R ?_⟩
  have hL := hR.isSpectrallyPositive.isLevyProcess
  exact ⟨hL, (isStableSpectrallyPositive_iff hα hL).1 hR⟩

end TauCeti
