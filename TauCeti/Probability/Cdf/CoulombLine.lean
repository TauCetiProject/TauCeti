/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf

/-!
# The one-dimensional Coulomb energy and distribution functions

For probability measures `μ` and `ν` on `ℝ` with a first moment, the Coulomb energy of `μ - ν`
for the one-dimensional kernel `-|x - y|` is twice the squared `L²` distance of the distribution
functions: `∫∫ -|x - y| d(μ - ν)(x) d(μ - ν)(y) = 2 ∫ (F_μ - F_ν)²`.

## Main declarations

* `TauCeti.integral_neg_abs_sub_eq_integral_cdf_sub_sq`: the identity above.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory
open scoped symmDiff

/-- The product mass of the symmetric difference of the coordinate half-lines at level `t` is
the symmetrized product of the two cumulative distribution functions. -/
lemma prod_measure_symmDiff_Iic (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (t : ℝ) :
    (α.prod β) ({p : ℝ × ℝ | p.1 ≤ t} ∆ {p | p.2 ≤ t}) =
      ENNReal.ofReal (ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t) +
        ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t)) := by
  have hρ : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have hτ : MeasurableSet {p : ℝ × ℝ | p.2 ≤ t} :=
    measurableSet_le measurable_snd measurable_const
  have hleft : {p : ℝ × ℝ | p.1 ≤ t} \ {p | p.2 ≤ t} = Set.Iic t ×ˢ Set.Ioi t := by
    ext p
    simp
  have hright : {p : ℝ × ℝ | p.2 ≤ t} \ {p | p.1 ≤ t} = Set.Ioi t ×ˢ Set.Iic t := by
    ext p
    simp [and_comm]
  rw [← ofReal_measureReal (measure_ne_top (α.prod β) _),
    measureReal_symmDiff_eq hρ hτ, hleft, hright, measureReal_prod_prod,
    measureReal_prod_prod, MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf β t,
    MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf α t]
  simp only [ProbabilityTheory.cdf_eq_real]
  congr 1
  ring

/-- The mean-distance kernel is integrable against the product of two finite real measures with
finite first moments. -/
lemma integrable_abs_sub_prod (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : Integrable (fun x => |x|) α) (hβ : Integrable (fun x => |x|) β) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (α.prod β) := by
  apply ((hα.comp_fst β).add (hβ.comp_snd α)).mono (by fun_prop)
  filter_upwards with p
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))] using norm_sub_le p.1 p.2

/-- The mean distance between two independent real laws is the integral of the symmetrized
product of their distribution functions. -/
lemma integral_abs_sub_eq_integral_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) :
    (∫ x, ∫ y, |x - y| ∂β ∂α) = ∫ t,
      (ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t) +
        ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t)) := by
  calc
    (∫ x, ∫ y, |x - y| ∂β ∂α) = ∫ p : ℝ × ℝ, |p.1 - p.2| ∂α.prod β :=
      (integral_prod _ (integrable_abs_sub_prod α β hα hβ)).symm
    _ = (∫⁻ p : ℝ × ℝ, ‖p.1 - p.2‖ₑ ∂α.prod β).toReal := by
      simpa only [Real.norm_eq_abs] using
        (integral_norm_eq_lintegral_eNorm (μ := α.prod β)
          (f := fun p : ℝ × ℝ => p.1 - p.2)
          (measurable_fst.sub measurable_snd).aestronglyMeasurable)
    _ = (∫⁻ t, (α.prod β) ({p : ℝ × ℝ | p.1 ≤ t} ∆ {p | p.2 ≤ t})).toReal := by
      rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff (α.prod β)
        measurable_fst.aemeasurable measurable_snd.aemeasurable]
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae]
      · congr 1
        apply lintegral_congr
        intro t
        exact prod_measure_symmDiff_Iic α β t
      · exact Filter.Eventually.of_forall fun t => add_nonneg
          (mul_nonneg (ProbabilityTheory.cdf_nonneg α t)
            (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one β t)))
          (mul_nonneg (ProbabilityTheory.cdf_nonneg β t)
            (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one α t)))
      · exact (((ProbabilityTheory.monotone_cdf α).measurable.mul
          (measurable_const.sub (ProbabilityTheory.monotone_cdf β).measurable)).add
          ((ProbabilityTheory.monotone_cdf β).measurable.mul
          (measurable_const.sub
            (ProbabilityTheory.monotone_cdf α).measurable))).aestronglyMeasurable

/-- With finite first moments, both products appearing in the symmetrized cdf formula for the
mean distance are integrable over the real line. -/
lemma integrable_cdf_products (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) :
    Integrable (fun t => ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t)) volume ∧
      Integrable (fun t => ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t)) volume := by
  let A : ℝ → ℝ := fun t => ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t)
  let B : ℝ → ℝ := fun t => ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t)
  have hAmeas : AEStronglyMeasurable A volume := by
    exact ((ProbabilityTheory.monotone_cdf α).measurable.mul
      (measurable_const.sub (ProbabilityTheory.monotone_cdf β).measurable)).aestronglyMeasurable
  have hBmeas : AEStronglyMeasurable B volume := by
    exact ((ProbabilityTheory.monotone_cdf β).measurable.mul
      (measurable_const.sub (ProbabilityTheory.monotone_cdf α).measurable)).aestronglyMeasurable
  have hA0 (t : ℝ) : 0 ≤ A t :=
    mul_nonneg (ProbabilityTheory.cdf_nonneg α t)
      (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one β t))
  have hB0 (t : ℝ) : 0 ≤ B t :=
    mul_nonneg (ProbabilityTheory.cdf_nonneg β t)
      (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one α t))
  have hsum : Integrable (fun t => A t + B t) volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hAmeas.add hBmeas)
      (Filter.Eventually.of_forall fun t => add_nonneg (hA0 t) (hB0 t))).mp
    simp only [A, B, Pi.add_apply]
    rw [← lintegral_congr fun t => prod_measure_symmDiff_Iic α β t,
      ← TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff (α.prod β)
        measurable_fst.aemeasurable measurable_snd.aemeasurable]
    apply ne_of_lt
    have hfin := (integrable_abs_sub_prod α β hα hβ).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    simpa only [Real.eNorm_eq_ofReal_abs, abs_abs] using hfin
  constructor
  · apply hsum.mono hAmeas
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hA0 t),
      abs_of_nonneg (add_nonneg (hA0 t) (hB0 t))]
    exact le_add_of_nonneg_right (hB0 t)
  · apply hsum.mono hBmeas
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hB0 t),
      abs_of_nonneg (add_nonneg (hA0 t) (hB0 t))]
    exact le_add_of_nonneg_left (hA0 t)

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory
open MeasureTheory.Measure

/-- The integrand in the distribution-function formula for the mean distance between two
real laws. -/
private noncomputable def cdfCrossTerm (α β : Measure ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t) +
    ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t)

private lemma cdfCrossTerm_apply (α β : Measure ℝ) (t : ℝ) :
    cdfCrossTerm α β t = ProbabilityTheory.cdf α t * (1 - ProbabilityTheory.cdf β t) +
      ProbabilityTheory.cdf β t * (1 - ProbabilityTheory.cdf α t) := rfl

/-- **The one-dimensional Coulomb kernel.** For probability measures `μ` and `ν` on `ℝ` with a
first moment, `∫∫ -|x - y| d(μ - ν)^{⊗2} = 2 ∫ (F_μ - F_ν)²`, where `F_μ` and `F_ν` are the
distribution functions. -/
theorem integral_neg_abs_sub_eq_integral_cdf_sub_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x|) μ) (hν : Integrable (fun x => |x|) ν) :
    (∫ x, ∫ y, -|x - y| ∂μ ∂μ) + (∫ x, ∫ y, -|x - y| ∂ν ∂ν) - 2 * ∫ x, ∫ y, -|x - y| ∂ν ∂μ
      = 2 * ∫ t, (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2 := by
  let A : ℝ → ℝ := fun t => cdfCrossTerm μ μ t
  let B : ℝ → ℝ := fun t => cdfCrossTerm ν ν t
  let C : ℝ → ℝ := fun t => cdfCrossTerm μ ν t
  have hA : Integrable A volume := by
    simp only [A, cdfCrossTerm]
    apply ((integrable_cdf_products μ μ hμ hμ).1.add
      (integrable_cdf_products μ μ hμ hμ).2).congr
    filter_upwards with t
    rfl
  have hB : Integrable B volume := by
    simp only [B, cdfCrossTerm]
    apply ((integrable_cdf_products ν ν hν hν).1.add
      (integrable_cdf_products ν ν hν hν).2).congr
    filter_upwards with t
    rfl
  have hC : Integrable C volume := by
    simp only [C, cdfCrossTerm]
    apply ((integrable_cdf_products μ ν hμ hν).1.add
      (integrable_cdf_products μ ν hμ hν).2).congr
    filter_upwards with t
    rfl
  simp only [integral_neg]
  rw [integral_abs_sub_eq_integral_cdf μ μ hμ hμ,
    integral_abs_sub_eq_integral_cdf ν ν hν hν, integral_abs_sub_eq_integral_cdf μ ν hμ hν]
  simp only [← cdfCrossTerm_apply]
  calc
    -(∫ t, A t) + -(∫ t, B t) - 2 * -(∫ t, C t) =
        -(∫ t, A t) - (∫ t, B t) + 2 * (∫ t, C t) := by ring
    _ = ∫ t, (-A t - B t + 2 * C t) := by
      have hnegA : Integrable (fun t => -A t) volume := hA.neg
      have hneg : Integrable (fun t => -A t - B t) volume := by
        apply (hA.neg.sub hB).congr
        filter_upwards with t
        rfl
      rw [integral_add hneg (hC.const_mul 2), integral_sub hnegA hB,
        integral_neg, integral_const_mul]
    _ = 2 * ∫ t, (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [A, B, C, cdfCrossTerm_apply]
      ring

end TauCeti
