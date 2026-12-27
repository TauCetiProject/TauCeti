/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.CharacteristicFunctional
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Infinitely divisible laws with an integrable jump measure

Let `T = (b, 0, ν)` be a Lévy–Khintchine triplet without Gaussian part whose Lévy measure
satisfies `∫ min (1, |x|) dν < ∞`. Its law needs no compensation of the small jumps: with

`d = b - ∫ x 1_{|x| ≤ 1} dν`,

it is the law of `d + ∫ x N(dx)`, for a Poisson random measure `N` on `ℝ` of intensity `ν`, whose
points are almost surely absolutely summable
(`TauCeti.Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_add_integral`).

Since `|d + ∫ x N(dx)| ≤ |d| + ∫ |x| N(dx)`, the Laplace functional of `N` bounds the Laplace
transform of the absolute value of a random variable `Y` with this law from below
(`TauCeti.HasLevyTriplet.expNeg_le_lintegral_expNeg`): for `c ≥ 0`,

`exp (-(c |d| + ∫ (1 - e^{-c |x|}) dν)) ≤ E e^{-c |Y|}`.

Applied to `t • T`, the bound is `exp (-t κ(c))` with `κ(c)` independent of `t`, so
`E (1 - e^{-|X_t|}) = O(t)` for a Lévy process with triplet `T`. This is what makes the
variation of its paths finite.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Sections 8 and 21.
-/

public section

open Complex MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A measure which integrates `min 1 |x|` integrates the truncation `x 1_{|x| ≤ 1}`. -/
theorem integrable_truncate_one_of_lintegral_min_one_abs_lt_top {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂ν < ∞) : Integrable (Real.truncate 1) ν := by
  refine ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x ↦ le_min zero_le_one (abs_nonneg x))).1 hν.ne).mono'
    (Real.measurable_truncate 1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : |x| ≤ 1
  · rw [Real.truncate_of_abs_le hx, Real.norm_eq_abs, min_eq_right hx]
  · rw [Real.truncate_of_lt_abs (not_le.1 hx), norm_zero]
    positivity

variable {T : LevyTriplet}

/-- **Laws without compensation.** Let `T = (b, 0, ν)` with `∫ min (1, |x|) dν < ∞`, and let `N` be
a Poisson random measure on `ℝ` of intensity `ν`. Then `b - ∫ x 1_{|x| ≤ 1} dν + ∫ x N(dx)` has the
triplet `T`. -/
theorem Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_add_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N T.levyMeasure) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) :
    HasLevyTriplet (P.map fun ω ↦
      T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure + ∫ x, x ∂N ω) T := by
  refine hasLevyTriplet_iff.2 fun u ↦ ?_
  have hm : Measurable fun ω ↦ ∫ x, x ∂N ω :=
    (stronglyMeasurable_id.integral_measure.comp_measurable hN.measurable).measurable
  have hfin : ∫⁻ x, min ‖u * x‖ₑ 1 ∂T.levyMeasure < ∞ := by
    refine (lintegral_mono (g := fun x ↦ (1 + ‖u‖ₑ) * ENNReal.ofReal (min 1 |x|))
      fun x ↦ ?_).trans_lt ?_
    · beta_reduce
      rw [min_comm 1 |x|, ENNReal.ofReal_min, ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs,
        eNorm_mul, mul_min, mul_one]
      exact min_le_min (by gcongr; exact le_add_self) le_self_add
    · rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top (by finiteness) hν
  have hfun := hN.integral_cexp_integral (f := fun x ↦ u * x) (by fun_prop) hfin
  rw [charFun_apply_real, integral_map (hm.const_add _).aemeasurable (by fun_prop),
    T.exponent_eq_of_integrable_truncate
      (integrable_truncate_one_of_lintegral_min_one_abs_lt_top hν), hσ]
  set d := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure
  have hsplit (ω : Ω) : cexp (u * ((d + ∫ x, x ∂N ω : ℝ) : ℂ) * I) =
      cexp (d * u * I) * cexp (I * ((∫ x, u * x ∂N ω : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, integral_const_mul]
    push_cast
    ring_nf
  simp_rw [hsplit]
  rw [integral_const_mul, hfun, ← Complex.exp_add]
  congr 1
  simp only [NNReal.coe_zero, ofReal_zero, zero_mul, zero_div, sub_zero]
  congr 2 with x
  push_cast
  ring_nf

/-- **The Laplace transform of the absolute value.** Let `μ` have the triplet `(b, 0, ν)` with
`∫ min (1, |x|) dν < ∞`, and let `d = b - ∫ x 1_{|x| ≤ 1} dν`. Then
`exp (-(c |d| + ∫ (1 - e^{-c |x|}) dν)) ≤ ∫ e^{-c |x|} dμ` for every `c ≥ 0`. -/
theorem HasLevyTriplet.expNeg_le_lintegral_expNeg {μ : Measure ℝ} (h : HasLevyTriplet μ T)
    (hσ : T.gaussVar = 0) (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (c : ℝ≥0∞) :
    (ENNReal.expNeg (c * ‖T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure‖ₑ +
        ∫⁻ x, 1 - (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂T.levyMeasure) : ℝ≥0∞) ≤
      ∫⁻ x, (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂μ := by
  have hN := Measure.isPoissonRandomMeasure_poissonLaw T.levyMeasure
  have hm : Measurable fun N : Measure ℝ ↦ ∫ x, x ∂N :=
    stronglyMeasurable_id.integral_measure.measurable
  have hlap := hN.laplaceFunctional_eq_expNeg (f := fun x ↦ c * ‖x‖ₑ) (by fun_prop)
  have hmap := hN.hasLevyTriplet_map_add_integral hσ hν
  simp only [Measure.laplaceFunctional_def, id_eq] at hlap hmap
  rw [h.measure_eq hmap, lintegral_map (by fun_prop) (hm.const_add _), ENNReal.expNeg_add,
    ENNReal.coe_mul, ← hlap, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun N ↦ ?_
  rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ENNReal.coe_le_coe,
    lintegral_const_mul _ (by fun_prop), ← mul_add]
  refine ENNReal.antitone_expNeg ?_
  gcongr
  exact (eNorm_add_le _ _).trans (by gcongr; exact eNorm_integral_le_lintegral_eNorm _)

end TauCeti
