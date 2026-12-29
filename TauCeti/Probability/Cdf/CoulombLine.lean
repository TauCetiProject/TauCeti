/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.EnergyDistance.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf

/-!
# The one-dimensional Coulomb energy and distribution functions

For s-finite measures `α` and `β` on `ℝ`, the mean distance is
`∫∫ |x - y| dβ(y) dα(x) = ∫ (α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t]) dt`, as an identity in `ℝ≥0∞`
with no moment assumption. For probability measures with distribution functions `F_α` and `F_β`
the integrand is `F_α (1 - F_β) + F_β (1 - F_α)`. With first moments, the energy distance of two
finite measures `μ` and `ν` on `ℝ` of equal total mass is `2 ∫ (μ(-∞, t] - ν(-∞, t])² dt`. For
probability measures this says that the Coulomb energy of `μ - ν` for the one-dimensional kernel
`-|x - y|` is twice the squared `L²` distance of the distribution functions:
`∫∫ -|x - y| d(μ - ν)(x) d(μ - ν)(y) = 2 ∫ (F_μ - F_ν)²`.

## Main declarations

* `MeasureTheory.Measure.lintegral_enorm_sub_eq_lintegral_Iic_mul_Ioi`: the mean-distance formula
  in `ℝ≥0∞` for s-finite measures, `∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t])`,
  and `MeasureTheory.Measure.lintegral_enorm_sub_eq_lintegral_cdf`, its form for probability
  measures, `∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (F_α (1 - F_β) + F_β (1 - F_α))`.
* `MeasureTheory.Measure.integral_abs_sub_eq_integral_Iic_mul_Ioi` and
  `MeasureTheory.Measure.integral_abs_sub_eq_integral_cdf`: the same formulas for Bochner
  integrals, for finite measures, respectively probability measures, with a first moment.
* `MeasureTheory.Measure.integrable_measureReal_Iic_mul_Ioi` and
  `MeasureTheory.Measure.integrable_cdf_mul_one_sub_cdf_add`: the integrands on the right of these
  Bochner formulas are integrable.
* `MeasureTheory.Measure.integrable_measureReal_Iic_sub_sq` and
  `MeasureTheory.Measure.integrable_cdf_sub_cdf_sq`: the squared differences
  `(μ(-∞, t] - ν(-∞, t])²` and `(F_μ - F_ν)²` below are integrable.
* `TauCeti.energyDist_eq_two_mul_integral_measureReal_Iic_sub_sq`: the energy distance of two
  finite measures on `ℝ` of equal mass with a first moment is `2 ∫ (μ(-∞, t] - ν(-∞, t])² dt`, and
  `TauCeti.energyDist_eq_two_mul_integral_cdf_sub_sq`: for probability measures it is
  `2 ∫ (F_μ - F_ν)²`.
* `MeasureTheory.Measure.integral_neg_abs_sub_eq_integral_cdf_sub_sq`: the Coulomb identity above.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped symmDiff

namespace MeasureTheory.Measure

/-- For an s-finite measure `β`, the `α.prod β`-mass of the symmetric difference of the half-planes
`{p | p.1 ≤ t}` and `{p | p.2 ≤ t}` is `α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t]`. -/
theorem prod_symmDiff_setOf_le (α β : Measure ℝ) [SFinite β] (t : ℝ) :
    (α.prod β) ({p : ℝ × ℝ | p.1 ≤ t} ∆ {p | p.2 ≤ t}) =
      α (Set.Iic t) * β (Set.Ioi t) + α (Set.Ioi t) * β (Set.Iic t) := by
  have hleft : {p : ℝ × ℝ | p.1 ≤ t} \ {p | p.2 ≤ t} = Set.Iic t ×ˢ Set.Ioi t := by
    ext p
    simp
  have hright : {p : ℝ × ℝ | p.2 ≤ t} \ {p | p.1 ≤ t} = Set.Ioi t ×ˢ Set.Iic t := by
    ext p
    simp [and_comm]
  rw [measure_symmDiff_eq (measurableSet_le measurable_fst measurable_const).nullMeasurableSet
    (measurableSet_le measurable_snd measurable_const).nullMeasurableSet, hleft, hright,
    prod_prod, prod_prod]

/-- **Mean distance and distribution functions.** For s-finite measures `α` and `β` on `ℝ`,
`∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t]) dt`, with no moment assumption. -/
theorem lintegral_enorm_sub_eq_lintegral_Iic_mul_Ioi (α β : Measure ℝ) [SFinite α] [SFinite β] :
    ∫⁻ p : ℝ × ℝ, ‖p.1 - p.2‖ₑ ∂α.prod β =
      ∫⁻ t, (α (Set.Iic t) * β (Set.Ioi t) + α (Set.Ioi t) * β (Set.Iic t)) := by
  rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff (α.prod β)
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact lintegral_congr fun t => prod_symmDiff_setOf_le α β t

private lemma Iic_mul_Ioi_add_eq_ofReal (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (t : ℝ) :
    α (Set.Iic t) * β (Set.Ioi t) + α (Set.Ioi t) * β (Set.Iic t) =
      ENNReal.ofReal (α.real (Set.Iic t) * β.real (Set.Ioi t) +
        α.real (Set.Ioi t) * β.real (Set.Iic t)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal]

private lemma measureReal_Iic_mul_Ioi_add_eq_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (t : ℝ) :
    α.real (Set.Iic t) * β.real (Set.Ioi t) + α.real (Set.Ioi t) * β.real (Set.Iic t) =
      cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t) := by
  rw [measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_eq_one_sub_cdf, ← cdf_eq_real,
    ← cdf_eq_real]
  ring

/-- **Mean distance and distribution functions.** For probability measures `α` and `β` on `ℝ`,
`∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (F_α (1 - F_β) + F_β (1 - F_α))`, with no moment assumption. -/
theorem lintegral_enorm_sub_eq_lintegral_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] :
    ∫⁻ p : ℝ × ℝ, ‖p.1 - p.2‖ₑ ∂α.prod β =
      ∫⁻ t, ENNReal.ofReal (cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)) := by
  rw [lintegral_enorm_sub_eq_lintegral_Iic_mul_Ioi]
  refine lintegral_congr fun t => ?_
  rw [Iic_mul_Ioi_add_eq_ofReal, measureReal_Iic_mul_Ioi_add_eq_cdf]

private lemma measurable_measureReal_Iic_mul_Ioi (α β : Measure ℝ) [IsFiniteMeasure α]
    [IsFiniteMeasure β] :
    Measurable fun t =>
      α.real (Set.Iic t) * β.real (Set.Ioi t) + α.real (Set.Ioi t) * β.real (Set.Iic t) := by
  have hIic (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Measurable fun t => ρ.real (Set.Iic t) :=
    Monotone.measurable fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.2 h)
  have hIoi (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Measurable fun t => ρ.real (Set.Ioi t) :=
    Antitone.measurable fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)
  exact ((hIic α).mul (hIoi β)).add ((hIoi α).mul (hIic β))

private lemma integrable_abs_sub_prod (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : Integrable (fun x => |x|) α) (hβ : Integrable (fun x => |x|) β) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (α.prod β) := by
  simpa only [Real.norm_eq_abs] using TauCeti.integrable_norm_sub_prod (μ := α) (ν := β)
    (by simpa only [Real.norm_eq_abs] using hα) (by simpa only [Real.norm_eq_abs] using hβ)

/-- For finite measures `α` and `β` on `ℝ` with a first moment, the integrand
`α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t]` of the mean-distance formula is integrable. -/
theorem integrable_measureReal_Iic_mul_Ioi (α β : Measure ℝ) [IsFiniteMeasure α]
    [IsFiniteMeasure β] (hα : Integrable (fun x => |x|) α) (hβ : Integrable (fun x => |x|) β) :
    Integrable fun t =>
      α.real (Set.Iic t) * β.real (Set.Ioi t) + α.real (Set.Ioi t) * β.real (Set.Iic t) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_measureReal_Iic_mul_Ioi α β).aestronglyMeasurable
    (.of_forall fun t => by positivity)).mp ?_
  simp only [← Iic_mul_Ioi_add_eq_ofReal, ← lintegral_enorm_sub_eq_lintegral_Iic_mul_Ioi]
  simpa only [Real.eNorm_eq_ofReal_abs, abs_abs] using
    (hasFiniteIntegral_iff_eNorm.mp (integrable_abs_sub_prod α β hα hβ).hasFiniteIntegral).ne

/-- For probability measures `α` and `β` on `ℝ` with a first moment, the integrand
`F_α (1 - F_β) + F_β (1 - F_α)` of the mean-distance formula is integrable. -/
theorem integrable_cdf_mul_one_sub_cdf_add (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) :
    Integrable fun t => cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t) :=
  (integrable_measureReal_Iic_mul_Ioi α β hα hβ).congr
    (.of_forall (measureReal_Iic_mul_Ioi_add_eq_cdf α β))

/-- For finite measures `μ` and `ν` on `ℝ` of equal total mass with a first moment, the squared
difference `t ↦ (μ(-∞, t] - ν(-∞, t])²` is integrable. -/
theorem integrable_measureReal_Iic_sub_sq (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ Set.univ = ν Set.univ) (hμ : Integrable (fun x => |x|) μ)
    (hν : Integrable (fun x => |x|) ν) :
    Integrable fun t => (μ.real (Set.Iic t) - ν.real (Set.Iic t)) ^ 2 := by
  have hreal : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal h
  have hA := integrable_measureReal_Iic_mul_Ioi μ μ hμ hμ
  have hB := integrable_measureReal_Iic_mul_Ioi ν ν hν hν
  have hC := integrable_measureReal_Iic_mul_Ioi μ ν hμ hν
  refine ((((hC.const_mul 2).sub hA).sub hB).div_const 2).congr (.of_forall fun t => ?_)
  simp only [Pi.sub_apply, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, hreal]
  ring

/-- For probability measures `μ` and `ν` on `ℝ` with a first moment, the squared difference
`t ↦ (F_μ t - F_ν t)²` of their distribution functions is integrable. -/
theorem integrable_cdf_sub_cdf_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x|) μ)
    (hν : Integrable (fun x => |x|) ν) :
    Integrable fun t => (cdf μ t - cdf ν t) ^ 2 := by
  simpa only [cdf_eq_real] using integrable_measureReal_Iic_sub_sq μ ν (by simp) hμ hν

/-- **Mean distance and distribution functions.** For finite measures `α` and `β` on `ℝ` with a
first moment, `∫∫ |x - y| dβ(y) dα(x) = ∫ (α(-∞, t] β(t, ∞) + α(t, ∞) β(-∞, t]) dt`. -/
theorem integral_abs_sub_eq_integral_Iic_mul_Ioi (α β : Measure ℝ) [IsFiniteMeasure α]
    [IsFiniteMeasure β] (hα : Integrable (fun x => |x|) α) (hβ : Integrable (fun x => |x|) β) :
    (∫ x, ∫ y, |x - y| ∂β ∂α) =
      ∫ t, (α.real (Set.Iic t) * β.real (Set.Ioi t) + α.real (Set.Ioi t) * β.real (Set.Iic t)) := by
  refine (integral_prod _ (integrable_abs_sub_prod α β hα hβ)).symm.trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => abs_nonneg _) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun t => by positivity)
      (measurable_measureReal_Iic_mul_Ioi α β).aestronglyMeasurable]
  simp only [← Real.eNorm_eq_ofReal_abs, ← Iic_mul_Ioi_add_eq_ofReal,
    lintegral_enorm_sub_eq_lintegral_Iic_mul_Ioi]

/-- **Mean distance and distribution functions.** For probability measures `α` and `β` on `ℝ`
with a first moment, `∫∫ |x - y| dβ(y) dα(x) = ∫ (F_α (1 - F_β) + F_β (1 - F_α))`. -/
theorem integral_abs_sub_eq_integral_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) :
    (∫ x, ∫ y, |x - y| ∂β ∂α) = ∫ t, (cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)) := by
  rw [integral_abs_sub_eq_integral_Iic_mul_Ioi α β hα hβ]
  exact integral_congr_ae (.of_forall (measureReal_Iic_mul_Ioi_add_eq_cdf α β))

end MeasureTheory.Measure

namespace TauCeti

/-- **Energy distance on the line.** For finite measures `μ` and `ν` on `ℝ` of equal total mass
with a first moment, the energy distance is twice the squared `L²` distance of the functions
`t ↦ μ(-∞, t]` and `t ↦ ν(-∞, t]`: `energyDist μ ν = 2 ∫ (μ(-∞, t] - ν(-∞, t])² dt`. -/
theorem energyDist_eq_two_mul_integral_measureReal_Iic_sub_sq (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x => |x|) μ) (hν : Integrable (fun x => |x|) ν) :
    energyDist μ ν = 2 * ∫ t, (μ.real (Set.Iic t) - ν.real (Set.Iic t)) ^ 2 := by
  have hreal : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal h
  have hA := Measure.integrable_measureReal_Iic_mul_Ioi μ μ hμ hμ
  have hB := Measure.integrable_measureReal_Iic_mul_Ioi ν ν hν hν
  have hC := Measure.integrable_measureReal_Iic_mul_Ioi μ ν hμ hν
  simp only [energyDist_def, Real.norm_eq_abs]
  rw [Measure.integral_abs_sub_eq_integral_Iic_mul_Ioi μ ν hμ hν,
    Measure.integral_abs_sub_eq_integral_Iic_mul_Ioi μ μ hμ hμ,
    Measure.integral_abs_sub_eq_integral_Iic_mul_Ioi ν ν hν hν, ← integral_const_mul,
    ← integral_sub (hC.const_mul 2) hA, ← integral_sub _ hB, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [← Set.compl_Iic, measureReal_compl measurableSet_Iic, hreal]
    ring
  · exact (hC.const_mul 2).sub hA

/-- **Energy distance on the line.** For probability measures `μ` and `ν` on `ℝ` with a first
moment, the energy distance is twice the squared `L²` distance of the distribution functions:
`energyDist μ ν = 2 ∫ (F_μ - F_ν)²`. -/
theorem energyDist_eq_two_mul_integral_cdf_sub_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x|) μ)
    (hν : Integrable (fun x => |x|) ν) :
    energyDist μ ν = 2 * ∫ t, (cdf μ t - cdf ν t) ^ 2 := by
  simpa only [cdf_eq_real] using
    energyDist_eq_two_mul_integral_measureReal_Iic_sub_sq μ ν (by simp) hμ hν

end TauCeti

namespace MeasureTheory.Measure

/-- **The one-dimensional Coulomb kernel.** For probability measures `μ` and `ν` on `ℝ` with a
first moment, `∫∫ -|x - y| d(μ - ν)^{⊗2} = 2 ∫ (F_μ - F_ν)²`, where `F_μ` and `F_ν` are the
distribution functions. The left side is the energy distance `TauCeti.energyDist μ ν`. -/
theorem integral_neg_abs_sub_eq_integral_cdf_sub_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x|) μ) (hν : Integrable (fun x => |x|) ν) :
    (∫ x, ∫ y, -|x - y| ∂μ ∂μ) + (∫ x, ∫ y, -|x - y| ∂ν ∂ν) - 2 * ∫ x, ∫ y, -|x - y| ∂ν ∂μ
      = 2 * ∫ t, (cdf μ t - cdf ν t) ^ 2 := by
  rw [← TauCeti.energyDist_eq_two_mul_integral_cdf_sub_sq μ ν hμ hν, TauCeti.energyDist_def]
  simp only [integral_neg, Real.norm_eq_abs]
  ring

end MeasureTheory.Measure
