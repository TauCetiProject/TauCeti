/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.Affine

/-!
# The Lévy–Khintchine triplet of a stable law

For `0 < α < 2` and `|β| ≤ 1`, the standard stable law `stableMeasure α β 1 0` in Nolan's `S₀`
parameterization has no Gaussian part, and its Lévy measure is `stableLevyMeasure α β`. The stable
exponent is an integral compensated by `sin x`, while a Lévy–Khintchine triplet compensates by the
truncation `x 1_{|x| ≤ 1}`; the drift `∫ (x 1_{|x| ≤ 1} - sin x) dν` accounts for the difference.
The law of scale `s > 0` and location `m` is the image of the standard one under `x ↦ s x + m`, and
its triplet is the image triplet.

At `α = 2` the law is normal and its triplet is given by `TauCeti.hasLevyTriplet_gaussianReal`.

## Main definitions

* `TauCeti.Probability.stableLevyTriplet α β`: the triplet of the standard stable law.

## Main results

* `TauCeti.Probability.exponent_stableLevyTriplet`: its exponent is `stableCharacteristicExponent`.
* `TauCeti.Probability.hasLevyTriplet_stableMeasure`: the triplet of `stableMeasure α β s m`.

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

end TauCeti.Probability
