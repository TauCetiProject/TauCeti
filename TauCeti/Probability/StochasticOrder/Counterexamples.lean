/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Separating stochastic orders

The two hazard orders together need not imply likelihood-ratio order
(Shaked and Shanthikumar, *Stochastic Orders*, Remark 1.C.2). The four-atom example has
only five possible pairs of cumulative masses. Both tail comparisons follow from their order,
but the likelihood-ratio inequality fails on the two middle atoms.

For the mean residual life order, a point mass as the upper law forces a support bound.
The first moment requirement also excludes nondegenerate Cauchy laws even from self-comparison.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### A four-point counterexample -/

private def fourPointMasses (a b : ℝ) : Prop :=
  a = 0 ∧ b = 0 ∨ a = 1 / 4 ∧ b = 1 / 10 ∨ a = 1 / 2 ∧ b = 2 / 5 ∨
    a = 3 / 4 ∧ b = 3 / 5 ∨ a = 1 ∧ b = 1

private theorem fourPointMasses.compare {a b c d : ℝ}
    (hx : fourPointMasses a b) (hy : fourPointMasses c d) (hac : a ≤ c) :
    (1 - c) * (1 - b) ≤ (1 - a) * (1 - d) ∧ c * b ≤ a * d := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hac <;> norm_num

/-- The uniform law on four consecutive points is below the law with masses
`(1,3,2,4)/10` in both hazard orders but not in likelihood-ratio order. -/
theorem not_likelihoodRatioLE_example :
    let μ : Measure ℝ := (4 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 +
      Measure.dirac 4)
    let ν : Measure ℝ := (1 / 10 : ℝ≥0∞) • Measure.dirac 1 + (3 / 10 : ℝ≥0∞) • Measure.dirac 2 +
      (2 / 10 : ℝ≥0∞) • Measure.dirac 3 + (4 / 10 : ℝ≥0∞) • Measure.dirac 4
    HazardRateLE μ ν ∧ ReversedHazardRateLE μ ν ∧ ¬ LikelihoodRatioLE μ ν := by
  intro μ ν
  have hu (s : Set ℝ) : μ.real s = 4⁻¹ * ((Measure.dirac 1).real s +
      (Measure.dirac 2).real s + (Measure.dirac 3).real s + (Measure.dirac 4).real s) := by
    simp (disch := finiteness) only [μ, measureReal_ennreal_smul_apply, measureReal_add_apply]
    norm_num
  have hv (s : Set ℝ) : ν.real s = 1 / 10 * (Measure.dirac 1).real s +
      3 / 10 * (Measure.dirac 2).real s + 2 / 10 * (Measure.dirac 3).real s +
      4 / 10 * (Measure.dirac 4).real s := by
    simp (disch := finiteness) only [ν, measureReal_def, add_apply, smul_apply,
      smul_eq_mul, ENNReal.toReal_add, ENNReal.toReal_mul]
    norm_num
  have : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by rw [hu]; norm_num)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.2 (by rw [hv]; norm_num)
  suffices HazardRateLE μ ν ∧ ReversedHazardRateLE μ ν by
    refine ⟨this.1, this.2, fun h ↦ ?_⟩
    have h23 := likelihoodRatioLE_def.1 h {2} {3}
      (measurableSet_singleton _) (measurableSet_singleton _) (by
        simp only [mem_singleton_iff, forall_eq]
        norm_num)
    norm_num [hu, hv, Measure.dirac_real_apply, Set.indicator] at h23
  have h (x : ℝ) : fourPointMasses (μ.real (Iic x)) (ν.real (Iic x)) := by
    unfold fourPointMasses
    simp only [hu, hv, Measure.dirac_real_Iic]
    rcases lt_or_ge x 1 with h₁ | h₁
    · norm_num [not_le.mpr h₁, show ¬ 2 ≤ x by linarith, show ¬ 3 ≤ x by linarith,
        show ¬ 4 ≤ x by linarith]
    rcases lt_or_ge x 2 with h₂ | h₂
    · norm_num [h₁, not_le.mpr h₂, show ¬ 3 ≤ x by linarith, show ¬ 4 ≤ x by linarith]
    rcases lt_or_ge x 3 with h₃ | h₃
    · norm_num [h₁, h₂, not_le.mpr h₃, show ¬ 4 ≤ x by linarith]
    rcases lt_or_ge x 4 with h₄ | h₄
    · norm_num [h₁, h₂, h₃, not_le.mpr h₄]
    · norm_num [h₁, h₂, h₃, h₄]
  have aux (x y : ℝ) (hxy : x ≤ y) :
      μ.real (Ioi y) * ν.real (Ioi x) ≤ μ.real (Ioi x) * ν.real (Ioi y) ∧
        μ.real (Iic y) * ν.real (Iic x) ≤ μ.real (Iic x) * ν.real (Iic y) := by
    rw [← compl_Iic, ← compl_Iic, measureReal_compl measurableSet_Iic,
      measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, probReal_univ]
    exact (h x).compare (h y) (measureReal_mono (Iic_subset_Iic.2 hxy))
  rw [hazardRateLE_def, reversedHazardRateLE_def]
  exact ⟨fun x y hxy ↦ (aux x y hxy).1, fun x y hxy ↦ (aux x y hxy).2⟩

/-! ### Mean residual life -/

/-- A finite measure is below the point mass at `c` in mean residual life order exactly
when it has a first moment and is carried by `(-∞, c]`. -/
theorem meanResidualLifeLE_dirac_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ} :
    MeanResidualLifeLE μ (Measure.dirac c) ↔ Integrable id μ ∧ ∀ᵐ x ∂μ, x ≤ c := by
  constructor
  · intro h
    refine ⟨h.integrable_left, ?_⟩
    have hc := h.integrable_left.max_sub_zero (measure_ne_top μ (Ioi c))
    have hle : (∫ x, max (x - c) 0 ∂μ) ≤ μ.real univ * (c - c) := by
      apply ge_of_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio c))
        |>.const_sub c |>.const_mul (μ.real univ))
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < c)
      have ht' := h.integrable_left.max_sub_zero (measure_ne_top μ (Ioi t))
      have hbound := h.le t
      rw [Measure.dirac_real_apply_of_mem (mem_Ioi.2 ht), one_mul, integral_dirac,
        max_eq_left (sub_nonneg.mpr ht.le)] at hbound
      exact (integral_mono hc ht' fun x ↦ max_le_max (sub_le_sub_left ht.le x) le_rfl).trans
        (hbound.trans (mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _))
          (sub_nonneg.mpr ht.le)))
    rw [sub_self, mul_zero] at hle
    have he := (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_right _ _) hc).1
      (le_antisymm hle (integral_nonneg fun _ ↦ le_max_right _ _))
    filter_upwards [he] with x hx
    exact sub_nonpos.1 ((le_max_left (x - c) 0).trans_eq hx)
  · rintro ⟨hμ, hle⟩
    suffices HazardRateLE μ (Measure.dirac c) from
      this.meanResidualLifeLE hμ (integrable_dirac eNorm_lt_top)
    refine hazardRateLE_def.2 fun x y hxy ↦ ?_
    by_cases hy : y < c
    · rw [Measure.dirac_real_apply_of_mem (mem_Ioi.2 hy),
        Measure.dirac_real_apply_of_mem (mem_Ioi.2 (hxy.trans_lt hy)), mul_one, mul_one]
      exact measureReal_mono (Ioi_subset_Ioi hxy)
    have hzero : μ (Ioi y) = 0 := by
      have hy' : ∀ᵐ x ∂μ, x ≤ y := hle.mono fun _ hx ↦ hx.trans (not_lt.mp hy)
      simpa only [not_le, Ioi_def] using ae_iff.1 hy'
    rw [measureReal_def, hzero, ENNReal.toReal_zero, zero_mul]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- Equal means do not suffice: after the lower atom is removed, the residual mean of the
uniform law on `{0,2}` exceeds that of the point mass at one. -/
theorem not_meanResidualLifeLE_two_point_dirac :
    let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2)
    (∫ x, x ∂μ) = 1 ∧ ¬ MeanResidualLifeLE μ (Measure.dirac 1) := by
  intro μ
  have : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    simp (disch := finiteness) only [μ, measureReal_ennreal_smul_apply, measureReal_add_apply]
    norm_num
  constructor
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
    norm_num
  · intro h
    have hle := (meanResidualLifeLE_dirac_iff.1 h).2
    rw [ae_iff] at hle
    norm_num [μ, smul_apply, add_apply, Measure.dirac_apply, Set.indicator] at hle

/-- The survival inequality alone holds for a law compared with itself, but the standard
Cauchy law has no first moment. -/
theorem not_meanResidualLifeLE_cauchy :
    ¬ MeanResidualLifeLE (cauchyMeasure 0 1) (cauchyMeasure 0 1) :=
  fun h ↦ Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero h.integrable_left

end TauCeti
