/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Quantile.Median

/-!
# Medians of real functions

A **median** of a real function `f` on a finite measure space is a level `m` such that each of
the sublevel set `{f ≤ m}` and the superlevel set `{m ≤ f}` carries at least half of the total
mass. Every almost everywhere measurable `f` has one, integrable or not: the quantile
`MeasureTheory.Measure.quantile` at level `1/2` of the law of `f` under the normalized measure.

Medians serve as the centre of level-set arguments where the mean does not. A truncation of
`(f - m)⁺` vanishes on `{f ≤ m}`, so on a set of at least half the measure, and the same holds for
`(m - f)⁺` on `{m ≤ f}`; inequalities that need a large zero set, such as the weak-type Poincaré
inequality behind the Sobolev–Poincaré inequality, apply to both. Nothing comparable holds for
the mean: `{f ≤ ∫ f}` may have arbitrarily small measure.

## Main declarations

* `TauCeti.exists_measure_univ_le_two_mul_measure_setOf_le_and_ge`: every almost everywhere
  measurable real function on a finite measure space has a median.
* `MeasureTheory.Measure.exists_measureReal_lt_le_half`: the same on a probability space, stated
  with strict inequalities: at most half of the mass lies strictly above the median, and at most
  half strictly below it.
* `MeasureTheory.Measure.exists_measure_Iio_eq_measure_Ioi`: a finite measure on the line that
  vanishes on points has equal mass on the two sides of some point.
* `TauCeti.exists_ae_eq_const_of_forall_half_lt_measureReal`: if every measurable set of positive
  mass carries more than half of the mass of a probability measure, every almost everywhere
  measurable real function is almost everywhere constant.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}

/-- **Existence of a median.** An almost everywhere measurable real function `f` on a finite
measure space has a median: a level `m` such that both `{f ≤ m}` and `{m ≤ f}` have at least half
of the total measure. One median is the quantile at level `1/2` of the law of `f` under the
normalized measure. -/
theorem exists_measure_univ_le_two_mul_measure_setOf_le_and_ge (hf : AEMeasurable f μ) :
    ∃ m, μ univ ≤ 2 * μ {x | f x ≤ m} ∧ μ univ ≤ 2 * μ {x | m ≤ f x} := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · exact ⟨0, by simp [h0]⟩
  -- The law `ν` of `f` under the normalized measure `μ / μ(univ)`.
  set ν : Measure ℝ := (μ univ)⁻¹ • μ.map f
  have hν : ∀ s, MeasurableSet s → ν s = (μ univ)⁻¹ * μ (f ⁻¹' s) := fun s hs => by
    rw [smul_apply, Measure.map_apply_of_aemeasurable hf hs, smul_eq_mul]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν univ MeasurableSet.univ, preimage_univ,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)]⟩
  -- A set of `ν`-mass at least `1/2` pulls back to a set carrying half of the mass of `μ`.
  have hhalf : ∀ s, MeasurableSet s → 2⁻¹ ≤ ν s → μ univ ≤ 2 * μ (f ⁻¹' s) := fun s hs h => by
    rw [hν s hs, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (measure_ne_top μ univ))] at h
    calc μ univ = 2 * (2⁻¹ * μ univ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * μ (f ⁻¹' s) := by gcongr
  have h2 : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- The median is the quantile of `ν` at level `1/2`: the cumulative distribution function
  -- reaches `1/2` there, and the mass strictly to its left is at most `1/2`.
  have hle : 2⁻¹ ≤ ν (Iic (ν.quantile 2⁻¹)) := by
    have h := ν.le_cdf_quantile (t := 2⁻¹) (by norm_num)
    rw [ProbabilityTheory.cdf_eq_real] at h
    exact h2 ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).2 h
  have hge : 2⁻¹ ≤ ν (Ici (ν.quantile 2⁻¹)) := by
    have h : ν (Iio (ν.quantile 2⁻¹)) ≤ 2⁻¹ :=
      h2 ▸ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) (by norm_num)).2
        (ν.measureReal_Iio_quantile_le (t := 2⁻¹) (by norm_num))
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left h 1
  exact ⟨ν.quantile 2⁻¹, hhalf _ measurableSet_Iic hle, hhalf _ measurableSet_Ici hge⟩

end TauCeti

namespace MeasureTheory.Measure

open Set

/-- A real random variable `f` on a probability space has a median: a value `m` such that at most
half of the mass lies where `f > m`, and at most half where `f < m`. -/
theorem exists_measureReal_lt_le_half {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : AEMeasurable f ν) :
    ∃ m, ν.real {x | m < f x} ≤ 2⁻¹ ∧ ν.real {x | f x < m} ≤ 2⁻¹ := by
  have h := (ν.map f).isMedian_quantile_half
  exact ⟨(ν.map f).quantile 2⁻¹,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Ioi ▸ h.measureReal_Ioi_le,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Iio ▸ h.measureReal_Iio_le⟩

/-- A finite measure on the line that vanishes on points has equal mass on the two sides of some
point, a median. For measures with atoms see
`TauCeti.exists_measure_univ_le_two_mul_measure_setOf_le_and_ge`. -/
theorem exists_measure_Iio_eq_measure_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : ∃ m, μ (Iio m) = μ (Ioi m) := by
  obtain ⟨m, hle, hge⟩ :=
    TauCeti.exists_measure_univ_le_two_mul_measure_setOf_le_and_ge (μ := μ) aemeasurable_id
  simp only [id_eq, Iic_def, Ici_def] at hle hge
  -- Both open rays from a median have at least half of the mass, and together they have all of it.
  have hadd : μ (Iio m) + μ (Ioi m) = μ univ := by
    rw [measure_congr Iio_ae_eq_Iic, ← compl_Iic, measure_add_measure_compl measurableSet_Iic]
  rw [← measure_congr Iio_ae_eq_Iic, ← hadd, two_mul] at hle
  rw [← measure_congr Ioi_ae_eq_Ici, ← hadd, two_mul] at hge
  exact ⟨m, le_antisymm (ENNReal.le_of_add_le_add_right (measure_ne_top μ _) hge)
    (ENNReal.le_of_add_le_add_left (measure_ne_top μ _) hle)⟩

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory

/-- If every measurable set of positive mass carries more than half of the mass of a probability
measure `μ`, every almost everywhere measurable real function `X` is almost everywhere constant:
it is almost everywhere equal to a median. -/
theorem exists_ae_eq_const_of_forall_half_lt_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ s, MeasurableSet s → 0 < μ.real s → 2⁻¹ < μ.real s) {X : Ω → ℝ}
    (hX : AEMeasurable X μ) : ∃ m, X =ᵐ[μ] fun _ => m := by
  obtain ⟨m, h₁, h₂⟩ := μ.exists_measureReal_lt_le_half hX.measurable_mk.aemeasurable
  have hnull {s : Set Ω} (hs : MeasurableSet s) (hle : μ.real s ≤ 2⁻¹) : μ s = 0 := by
    by_contra hne
    exact (h s hs (ENNReal.toReal_pos hne (measure_ne_top μ s))).not_ge hle
  exact ⟨m, hX.ae_eq_mk.trans <| measure_mono_null (fun x (hx : hX.mk X x ≠ m) =>
    hx.lt_or_gt.symm) (measure_union_null
      (hnull (measurableSet_lt measurable_const hX.measurable_mk) h₁)
      (hnull (measurableSet_lt hX.measurable_mk measurable_const) h₂))⟩

end TauCeti
