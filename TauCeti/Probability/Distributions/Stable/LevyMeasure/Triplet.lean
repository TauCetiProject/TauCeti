/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.Affine
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.CompensatedSine

/-!
# The Lévy–Khintchine triplet of a stable law

For `0 < α < 2` and `|β| ≤ 1`, the standard stable law `stableMeasure α β 1 0` in Nolan's `S₀`
parameterization has no Gaussian part, and its Lévy measure is `stableLevyMeasure α β`. The stable
exponent is an integral compensated by `sin x`, while a Lévy–Khintchine triplet compensates by the
truncation `x 1_{|x| ≤ 1}`; the drift `∫ (x 1_{|x| ≤ 1} - sin x) dν` accounts for the difference.
The law of scale `s > 0` and location `m` is the image of the standard one under `x ↦ s x + m`, and
its triplet is the image triplet.

At index one the drift is explicit: for `stableMeasure 1 β s m` it is
`m + (2 / π) β s (γ - 1 - log s)`, with `γ` Euler's constant. The logarithm comes from the change of
truncation level under a dilation, which at index one is not absorbed by a power of `s`.

At `α = 2` the law is normal and its triplet is given by `TauCeti.hasLevyTriplet_gaussianReal`.

## Main definitions

* `TauCeti.Probability.stableLevyTriplet α β`: the triplet of the standard stable law.

## Main results

* `TauCeti.Probability.exponent_stableLevyTriplet`: its exponent is `stableCharacteristicExponent`.
* `TauCeti.Probability.hasLevyTriplet_stableMeasure`: the triplet of `stableMeasure α β s m`.
* `TauCeti.Probability.mapAffine_stableLevyTriplet_one_drift`: its drift for `α = 1`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, section 14.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α β : ℝ}

/-- The stable Lévy measure integrates `min 1 x²`, for all parameters. -/
theorem integrable_min_one_sq_stableLevyMeasure (α β : ℝ) :
    Integrable (fun x ↦ min 1 (x ^ 2)) (stableLevyMeasure α β) := by
  have hcover : Metric.ball (0 : ℝ) 1 ∪ {x | (1 : ℝ) / 2 < |x|} = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases lt_or_ge |x| 1 with hx | hx
    · exact Or.inl (by simpa using hx)
    · exact Or.inr (mem_ofPred.2 (by linarith))
  have := isFiniteMeasure_stableLevyMeasure_restrict_abs_gt (α := α) (β := β)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hnn (x : ℝ) : 0 ≤ min 1 (x ^ 2) := by positivity
  rw [← integrableOn_univ, ← hcover]
  refine IntegrableOn.union ((integrableOn_sq_stableLevyMeasure α β 1).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)) (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ ?_))
  · rw [norm_of_nonneg (hnn x)]
    exact min_le_right _ _
  · rw [norm_of_nonneg (hnn x)]
    exact min_le_left _ _

/-- The Lévy–Khintchine triplet of the standard stable law `stableMeasure α β 1 0`, for
`0 < α < 2` and `|β| ≤ 1`. For other parameters all three components are
zero. -/
def stableLevyTriplet (α β : ℝ) : LevyTriplet where
  drift := ∫ x, truncate 1 x - sin x ∂stableLevyMeasure α β
  gaussVar := 0
  levyMeasure := stableLevyMeasure α β
  measure_zero := measure_singleton 0
  lintegral_min_lt_top := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x ↦ le_min zero_le_one (sq_nonneg x))).2
      (integrable_min_one_sq_stableLevyMeasure α β) |>.lt_top

/-- The drift of the standard stable triplet. -/
@[simp]
theorem stableLevyTriplet_drift (α β : ℝ) : (stableLevyTriplet α β).drift =
    ∫ x, truncate 1 x - sin x ∂stableLevyMeasure α β :=
  (rfl)

/-- The standard stable triplet has no Gaussian part. -/
@[simp]
theorem stableLevyTriplet_gaussVar (α β : ℝ) : (stableLevyTriplet α β).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the standard stable triplet. -/
@[simp]
theorem stableLevyTriplet_levyMeasure (α β : ℝ) :
    (stableLevyTriplet α β).levyMeasure = stableLevyMeasure α β :=
  (rfl)

/-- The Lévy–Khintchine exponent of the standard stable triplet is the stable characteristic
exponent. -/
@[simp]
theorem exponent_stableLevyTriplet (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) (t : ℝ) :
    (stableLevyTriplet α β).exponent t = stableCharacteristicExponent α β t := by
  -- The drift restores the difference of the two compensators `truncate 1 x` and `sin x`.
  have hdrift : Integrable (fun x ↦ ((truncate 1 x - sin x : ℝ) : ℂ) * (t * Complex.I))
      (stableLevyMeasure α β) :=
    (integrable_truncate_one_sub_sin
      (stableLevyTriplet α β).lintegral_min_lt_top).ofReal.mul_const _
  have hint : ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * sin x : ℝ) * Complex.I)
        ∂stableLevyMeasure α β =
      ((∫ x, truncate 1 x - sin x ∂stableLevyMeasure α β : ℝ) : ℂ) * (t * Complex.I) +
        ∫ x, levyIntegrand t x ∂stableLevyMeasure α β := by
    rw [← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hdrift ((stableLevyTriplet α β).integrable_levyIntegrand t)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [levyIntegrand_def]
    push_cast
    ring
  rw [← integral_exp_sub_one_sub_sin_stableLevyMeasure hα hβ, hint, LevyTriplet.exponent_def]
  simp [mul_assoc]

/-- **The triplet of a stable law.** For `0 < α < 2`, `|β| ≤ 1` and `s ≠ 0`, the law
`stableMeasure α β s m` has the image of the standard stable triplet under `x ↦ s x + m`. -/
theorem hasLevyTriplet_stableMeasure (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {s : ℝ≥0} (hs : s ≠ 0)
    (m : ℝ) :
    HasLevyTriplet (stableMeasure α β s m)
      ((stableLevyTriplet α β).mapAffine (NNReal.coe_ne_zero.2 hs) m) :=
  hasLevyTriplet_iff.2 fun t ↦ by
    rw [charFun_stableMeasure (Ioo_subset_Ioc_self hα) hβ, LevyTriplet.exponent_mapAffine,
      exponent_stableLevyTriplet hα hβ, add_comm, Complex.ofReal_mul]

/-! ### The drift at index one -/

/-- At index one, the integral of the difference `x 1_{|x| ≤ c} - sin x` of two compensators against
the stable Lévy measure of skewness `β` is `(2 / π) β (γ - 1 + log c)`, for `c > 0`. -/
theorem integral_truncate_sub_sin_stableLevyMeasure_one (hβ : |β| ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∫ x, truncate c x - sin x ∂stableLevyMeasure 1 β =
      2 / π * β * (eulerMascheroniConstant - 1 + log c) := by
  have hpos (x : ℝ) (hx : x ∈ Ioi 0) (y : ℝ) : x ^ (-((1 : ℝ) + 1)) • y = y / x ^ 2 := by
    rw [rpow_neg (le_of_lt hx), one_add_one_eq_two, rpow_two, smul_eq_mul, inv_mul_eq_div]
  have hint : Integrable (fun x ↦ truncate c x - sin x) (stableLevyMeasure 1 β) := by
    simpa using integrable_truncate_sub_sin (stableLevyTriplet 1 β).lintegral_min_lt_top hc
  have hneg : ∫ x in Ioi (0 : ℝ), x ^ (-((1 : ℝ) + 1)) • (truncate c (-x) - sin (-x)) =
      -(eulerMascheroniConstant - 1 + log c) := by
    rw [← integral_Ioi_truncate_sub_sin_div_sq hc, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [hpos x hx, truncate_neg, sin_neg]
    ring
  rw [integral_stableLevyMeasure_eq ⟨one_pos, one_lt_two⟩ hβ hint, hneg,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hpos x hx _,
    integral_Ioi_truncate_sub_sin_div_sq hc]
  have hΓ : Gamma (1 + 1) = 1 := by rw [one_add_one_eq_two, Gamma_two]
  rw [hΓ, mul_one, sin_pi_div_two]
  simp only [smul_eq_mul]
  ring

/-- **The drift of a stable law of index one.** For `|β| ≤ 1` and `s ≠ 0`, the triplet of
`stableMeasure 1 β s m` has drift `m + (2 / π) β s (γ - 1 - log s)`, where `γ` is Euler's constant.
Without skewness the drift is the location `m`. -/
theorem mapAffine_stableLevyTriplet_one_drift (hβ : |β| ≤ 1) {s : ℝ≥0} (hs : s ≠ 0) (m : ℝ) :
    ((stableLevyTriplet 1 β).mapAffine (NNReal.coe_ne_zero.2 hs) m).drift =
      m + 2 / π * β * s * (eulerMascheroniConstant - 1 - log s) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hint1 : Integrable (fun x ↦ truncate 1 x - sin x) (stableLevyMeasure 1 β) := by
    simpa using integrable_truncate_sub_sin (stableLevyTriplet 1 β).lintegral_min_lt_top one_pos
  have hint2 : Integrable (fun x ↦ x * ((Icc (-(s : ℝ)⁻¹) (s : ℝ)⁻¹).indicator 1 x -
      (Icc (-1) 1).indicator 1 x)) (stableLevyMeasure 1 β) := by
    simpa using integrable_mul_indicator_sub_indicator
      (stableLevyTriplet 1 β).lintegral_min_lt_top (inv_pos.2 hs')
  rw [LevyTriplet.mapAffine_drift, stableLevyTriplet_drift, stableLevyTriplet_levyMeasure,
    abs_of_pos hs', add_right_comm, ← mul_add, ← integral_add hint1 hint2]
  have (x : ℝ) : truncate 1 x - sin x + (truncate (s : ℝ)⁻¹ x - truncate 1 x) =
      truncate (s : ℝ)⁻¹ x - sin x := by ring
  simp only [← truncate_sub_truncate, this]
  rw [integral_truncate_sub_sin_stableLevyMeasure_one hβ (inv_pos.2 hs'), log_inv]
  ring

end TauCeti.Probability
