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

For probability measures `α` and `β` on `ℝ` with distribution functions `F_α` and `F_β`, the mean
distance is `∫∫ |x - y| dβ(y) dα(x) = ∫ (F_α (1 - F_β) + F_β (1 - F_α))`, as an identity in
`ℝ≥0∞` with no moment assumption. With first moments, the energy distance of two laws on `ℝ`, and
hence the Coulomb energy of `μ - ν` for the one-dimensional kernel `-|x - y|`, is twice the
squared `L²` distance of the distribution functions:
`∫∫ -|x - y| d(μ - ν)(x) d(μ - ν)(y) = 2 ∫ (F_μ - F_ν)²`.

## Main declarations

* `MeasureTheory.Measure.lintegral_enorm_sub_eq_lintegral_cdf`: the mean-distance formula in
  `ℝ≥0∞`, `∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (F_α (1 - F_β) + F_β (1 - F_α))`.
* `MeasureTheory.Measure.integral_abs_sub_eq_integral_cdf`: the same formula for Bochner
  integrals, for laws with a first moment.
* `TauCeti.energyDist_eq_two_mul_integral_cdf_sub_sq`: the energy distance of two laws on `ℝ` with
  a first moment is `2 ∫ (F_μ - F_ν)²`.
* `MeasureTheory.Measure.integral_neg_abs_sub_eq_integral_cdf_sub_sq`: the Coulomb identity above.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped symmDiff

namespace MeasureTheory.Measure

/-- The integrand `F_α (1 - F_β) + F_β (1 - F_α)` of the mean-distance formula. -/
private noncomputable def cdfCrossTerm (α β : Measure ℝ) (t : ℝ) : ℝ :=
  cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)

private lemma cdfCrossTerm_nonneg (α β : Measure ℝ) (t : ℝ) : 0 ≤ cdfCrossTerm α β t :=
  add_nonneg (mul_nonneg (cdf_nonneg α t) (sub_nonneg.mpr (cdf_le_one β t)))
    (mul_nonneg (cdf_nonneg β t) (sub_nonneg.mpr (cdf_le_one α t)))

private lemma measurable_cdfCrossTerm (α β : Measure ℝ) : Measurable (cdfCrossTerm α β) :=
  ((monotone_cdf α).measurable.mul (measurable_const.sub (monotone_cdf β).measurable)).add
    ((monotone_cdf β).measurable.mul (measurable_const.sub (monotone_cdf α).measurable))

/-- The `α.prod β`-mass of the symmetric difference of the half-planes `{p | p.1 ≤ t}` and
`{p | p.2 ≤ t}` is `F_α(t) (1 - F_β(t)) + F_β(t) (1 - F_α(t))`, where `F_α` and `F_β` are the
distribution functions. -/
theorem prod_symmDiff_setOf_le (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (t : ℝ) :
    (α.prod β) ({p : ℝ × ℝ | p.1 ≤ t} ∆ {p | p.2 ≤ t}) =
      ENNReal.ofReal (cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)) := by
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
    measureReal_prod_prod, measureReal_Ioi_eq_one_sub_cdf β t, measureReal_Ioi_eq_one_sub_cdf α t]
  simp only [cdf_eq_real]
  congr 1
  ring

/-- **Mean distance and distribution functions.** For probability measures `α` and `β` on `ℝ`,
`∫⁻ |x - y| d(α ⊗ β) = ∫⁻ (F_α (1 - F_β) + F_β (1 - F_α))`, with no moment assumption. -/
theorem lintegral_enorm_sub_eq_lintegral_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] :
    ∫⁻ p : ℝ × ℝ, ‖p.1 - p.2‖ₑ ∂α.prod β =
      ∫⁻ t, ENNReal.ofReal (cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)) := by
  rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff (α.prod β)
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact lintegral_congr fun t => prod_symmDiff_setOf_le α β t

private lemma integrable_abs_sub_prod (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : Integrable (fun x => |x|) α) (hβ : Integrable (fun x => |x|) β) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (α.prod β) := by
  simpa only [Real.rpow_one, Real.norm_eq_abs] using
    TauCeti.integrable_norm_sub_rpow_prod (μ := α) (ν := β) zero_le_one
      (by simpa only [Real.rpow_one, Real.norm_eq_abs] using hα)
      (by simpa only [Real.rpow_one, Real.norm_eq_abs] using hβ)

private lemma integrable_cdfCrossTerm (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) : Integrable (cdfCrossTerm α β) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (measurable_cdfCrossTerm α β).aestronglyMeasurable
    (.of_forall (cdfCrossTerm_nonneg α β))).mp ?_
  simp only [cdfCrossTerm]
  rw [← lintegral_enorm_sub_eq_lintegral_cdf]
  have hfin := (integrable_abs_sub_prod α β hα hβ).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  simpa only [Real.eNorm_eq_ofReal_abs, abs_abs] using hfin.ne

/-- **Mean distance and distribution functions.** For probability measures `α` and `β` on `ℝ`
with a first moment, `∫∫ |x - y| dβ(y) dα(x) = ∫ (F_α (1 - F_β) + F_β (1 - F_α))`. -/
theorem integral_abs_sub_eq_integral_cdf (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable (fun x => |x|) α)
    (hβ : Integrable (fun x => |x|) β) :
    (∫ x, ∫ y, |x - y| ∂β ∂α) = ∫ t, (cdf α t * (1 - cdf β t) + cdf β t * (1 - cdf α t)) := by
  calc
    (∫ x, ∫ y, |x - y| ∂β ∂α) = ∫ p : ℝ × ℝ, |p.1 - p.2| ∂α.prod β :=
      (integral_prod _ (integrable_abs_sub_prod α β hα hβ)).symm
    _ = ∫ t, cdfCrossTerm α β t := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => abs_nonneg _) (by fun_prop),
        integral_eq_lintegral_of_nonneg_ae (.of_forall (cdfCrossTerm_nonneg α β))
          (measurable_cdfCrossTerm α β).aestronglyMeasurable]
      have h := lintegral_enorm_sub_eq_lintegral_cdf α β
      simp only [Real.eNorm_eq_ofReal_abs] at h
      rw [h]
      rfl

end MeasureTheory.Measure

namespace TauCeti

/-- **Energy distance on the line.** For probability measures `μ` and `ν` on `ℝ` with a first
moment, the energy distance is twice the squared `L²` distance of the distribution functions:
`energyDist μ ν = 2 ∫ (F_μ - F_ν)²`. -/
theorem energyDist_eq_two_mul_integral_cdf_sub_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x|) μ)
    (hν : Integrable (fun x => |x|) ν) :
    energyDist μ ν = 2 * ∫ t, (cdf μ t - cdf ν t) ^ 2 := by
  have hA := Measure.integrable_cdfCrossTerm μ μ hμ hμ
  have hB := Measure.integrable_cdfCrossTerm ν ν hν hν
  have hC := Measure.integrable_cdfCrossTerm μ ν hμ hν
  simp only [energyDist_def, Real.norm_eq_abs]
  rw [Measure.integral_abs_sub_eq_integral_cdf μ ν hμ hν,
    Measure.integral_abs_sub_eq_integral_cdf μ μ hμ hμ,
    Measure.integral_abs_sub_eq_integral_cdf ν ν hν hν]
  change 2 * (∫ t, Measure.cdfCrossTerm μ ν t) - (∫ t, Measure.cdfCrossTerm μ μ t) -
    (∫ t, Measure.cdfCrossTerm ν ν t) = _
  have hCA : Integrable (fun t => 2 * Measure.cdfCrossTerm μ ν t - Measure.cdfCrossTerm μ μ t) :=
    (hC.const_mul 2).sub hA
  rw [← integral_const_mul, ← integral_sub (hC.const_mul 2) hA, ← integral_sub hCA hB,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Measure.cdfCrossTerm]
  ring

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
