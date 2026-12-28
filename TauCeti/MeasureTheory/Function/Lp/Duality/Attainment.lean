/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Attainment in the pairing of L∞ with L¹

For a scalar function `a` with finite nonzero essential supremum, every integrable density
`F` representing a nonzero vector `y` as `∫ a • F` satisfies `‖F‖₁ ≥ ‖y‖ / ‖a‖_∞`. Equality
forces `F` to vanish almost everywhere off the top level set of `‖a‖`. For a Banach target
and a σ-finite measure, a density of this cost exists exactly when that set has positive
measure.

Taking values in a dual space gives the attainment criterion for the quotient norm of a
single coefficient functional at the supremum endpoint.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  {μ : Measure Ω} {a : Ω → 𝕜} {F : Ω → E}

/-- Equality in the endpoint integral bound forces the density to be supported, up to
a null set, where the multiplier has its essential supremum. -/
theorem AEStronglyMeasurable.ae_eq_zero_of_eNorm_integral_smul_eq
    (ha : AEStronglyMeasurable a μ) (hF : AEStronglyMeasurable F μ)
    (he : ‖∫ ω, a ω • F ω ∂μ‖ₑ = eLpNorm a ∞ μ * eLpNorm F 1 μ) :
    ∀ᵐ ω ∂μ, ‖a ω‖ₑ ≠ eLpNorm a ∞ μ → F ω = 0 := by
  have hle : (fun ω ↦ ‖a ω • F ω‖ₑ) ≤ᵐ[μ] fun ω ↦ eLpNorm a ∞ μ * ‖F ω‖ₑ := by
    rw [eLpNorm_exponent_top ha]
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with ω hω
    rw [eNorm_smul]
    gcongr
  have hnorm : (∫⁻ ω, eLpNorm a ∞ μ * ‖F ω‖ₑ ∂μ) = ‖∫ ω, a ω • F ω ∂μ‖ₑ := by
    rw [lintegral_const_mul'' _ hF.eNorm, he, eLpNorm_one_eq_lintegral_eNorm hF]
  have heq := ae_eq_of_ae_le_of_lintegral_le hle
    (ne_top_of_le_ne_top (hnorm.trans_ne eNorm_ne_top) (lintegral_mono_ae hle))
    (hF.eNorm.const_mul _)
    (hnorm.trans_le (eNorm_integral_le_lintegral_eNorm _))
  filter_upwards [heq] with ω hω hne
  by_contra h
  rw [eNorm_smul] at hω
  exact hne ((ENNReal.mul_left_inj (eNorm_ne_zero.mpr h) eNorm_ne_top).mp hω)

variable [CompleteSpace E] {y : E}

/-- A set of finite positive measure where the multiplier has constant nonzero modulus `M`
yields a density of norm `‖y‖ / M` for any prescribed moment `y`. -/
theorem AEStronglyMeasurable.exists_integral_smul_eq_of_eNorm_eq
    (ha : AEStronglyMeasurable a μ) {M : ℝ≥0∞} (hM : M ≠ 0)
    {s : Set Ω} (hs : MeasurableSet s) (hs₀ : μ s ≠ 0) (hs' : μ s ≠ ∞)
    (hlevel : ∀ ω ∈ s, ‖a ω‖ₑ = M) (y : E) :
    ∃ F : Ω → E, Integrable F μ ∧ (∫ ω, a ω • F ω ∂μ) = y ∧
      eLpNorm F 1 μ = ‖y‖ₑ / M := by
  have hpos : 0 < μ.real s := ENNReal.toReal_pos hs₀ hs'
  have hn (ω) (hω : ω ∈ s) : a ω ≠ 0 := eNorm_ne_zero.mp ((hlevel ω hω).trans_ne hM)
  let v := (μ.real s)⁻¹ • y
  let F := s.indicator fun ω ↦ (a ω)⁻¹ • v
  have hm : AEStronglyMeasurable (fun ω ↦ (a ω)⁻¹ • v) μ := ha.inv₀.smul aestronglyMeasurable_const
  have hnorm : eLpNorm F 1 μ = ‖y‖ₑ / M := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm hm.restrict]
    calc
      _ = ∫⁻ _ in s, M⁻¹ * ‖v‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem hs] with ω hω
        rw [eNorm_smul, eNorm_inv (hn ω hω), hlevel ω hω]
      _ = _ := by
        unfold v
        rw [setLIntegral_const, eNorm_smul, eNorm_inv hpos.ne', ← ofReal_norm,
          Real.norm_eq_abs, abs_of_pos hpos, measureReal_def, ENNReal.ofReal_toReal hs',
          div_eq_mul_inv]
        calc
          _ = ‖y‖ₑ * M⁻¹ * ((μ s)⁻¹ * μ s) := by ac_rfl
          _ = _ := by rw [ENNReal.inv_mul_cancel hs₀ hs', mul_one]
  refine ⟨F, ?_, ?_, hnorm⟩
  · rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_pos zero_lt_one, hnorm]
    exact ENNReal.div_lt_top eNorm_ne_top hM
  · have he : (fun ω ↦ a ω • F ω) = s.indicator (fun _ ↦ v) := by
      funext ω
      by_cases hω : ω ∈ s
      · simp only [F, Set.indicator_of_mem hω, smul_inv_smul₀ (hn ω hω)]
      · simp [F, hω]
    rw [he, integral_indicator_const _ hs]
    exact smul_inv_smul₀ hpos.ne' _

/-- For a nonzero essentially bounded scalar multiplier on a σ-finite space, a nonzero
moment has a least-cost integrable density attaining the Hölder bound if and only if the
modulus of the multiplier takes its essential supremum on a set of positive measure. -/
theorem MemLp.exists_integral_smul_eq_eLpNorm_one_eq_iff [SigmaFinite μ]
    (ha : MemLp a ∞ μ) (ha₀ : eLpNorm a ∞ μ ≠ 0) (hy : y ≠ 0) :
    (∃ F : Ω → E, Integrable F μ ∧ (∫ ω, a ω • F ω ∂μ) = y ∧
      eLpNorm F 1 μ = ‖y‖ₑ / eLpNorm a ∞ μ) ↔
      0 < μ {ω | ‖a ω‖ₑ = eLpNorm a ∞ μ} := by
  constructor
  · rintro ⟨F, hF, hFy, hnorm⟩
    have hs := ha.aestronglyMeasurable.ae_eq_zero_of_eNorm_integral_smul_eq
      hF.aestronglyMeasurable (by
        rw [hFy, hnorm, mul_comm, ENNReal.div_mul_cancel ha₀ ha.eLpNorm_ne_top])
    refine pos_iff_ne_zero.mpr fun hzero ↦ hy (hFy.symm.trans ?_)
    have he : (fun ω ↦ a ω • F ω) =ᵐ[μ] 0 := by
      filter_upwards [hs, measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω hne
      simp [hω hne]
    simp [integral_congr_ae he]
  · intro hpos
    obtain ⟨t, ht, htm, hte⟩ :=
      (nullMeasurableSet_eq_fun ha.aestronglyMeasurable.eNorm
        (aemeasurable_const (b := eLpNorm a ∞ μ))).exists_measurable_subset_ae_eq
    obtain ⟨s, hs, hst, hs₀, hs'⟩ :=
      Measure.exists_subset_measure_lt_top htm (hpos.trans_eq (measure_congr hte).symm)
    exact ha.aestronglyMeasurable.exists_integral_smul_eq_of_eNorm_eq ha₀ hs hs₀.ne' hs'.ne
      (fun _ hω ↦ ht (hst hω)) y

end MeasureTheory
