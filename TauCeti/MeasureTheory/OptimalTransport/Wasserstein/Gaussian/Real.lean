/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rademacher
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Wasserstein distances to Gaussian laws on the real line

A real Gaussian law `N(m, v)` has finite moments of every finite order. So it lies in the
finite-moment component of the `p`-Wasserstein distance for every finite `p`: by
`TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment`, a probability law on `ℝ`
is at finite `W_p`-distance from `N(m, v)` exactly when it has a finite `p`-th moment.

The distance from `N(m, v)` to the unit mass at its mean is the mean absolute deviation, so
`W₁(δ_m, N(m, v)) = √(2v/π)`. The distance from `N(0, v)` to the Rademacher law, with masses
`1/2` at `±1`, is `E | |X| - 1 |`, an instance of the formula
`TauCeti.wassersteinEDist_rademacherMeasure_of_isNegInvariant` for symmetric laws. These values
are the reference points against which bounds on the distance to the standard normal law, such as
those of Stein's method, are tested. Conversely, weak duality with the `1`-Lipschitz function `|x|`
bounds the distance from `N(0, v)` to any measure `μ` from below by
`E|X| - ∫ |x| dμ = √(2v/π) - ∫ |x| dμ`.

## Main results

* `TauCeti.hasFiniteMoment_gaussianReal`: a real Gaussian law has a finite `p`-th moment for every
  finite `p`.
* `TauCeti.wassersteinEDist_dirac_gaussianReal`: `W₁(δ_m, N(m, v)) = √(2v/π)`.
* `TauCeti.wassersteinEDist_rademacherMeasure_gaussianReal`: the `W₁`-distance from the
  Rademacher law to `N(0, v)` is `E | |X| - 1 |`.
* `TauCeti.ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal`:
  `√(2v/π) - ∫ |x| dμ ≤ W₁(μ, N(0, v))`.
* `TauCeti.wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs`:
  `W₁(μ, N(0, v)) ≤ √(2v/π) + ∫ |x| dμ` for a probability measure `μ` with a finite first moment.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti

/-- A real Gaussian law has a finite `p`-th moment for every finite exponent `p`. -/
theorem hasFiniteMoment_gaussianReal {p : ℝ≥0∞} (hp : p ≠ ∞) (m : ℝ) (v : ℝ≥0) :
    HasFiniteMoment p (gaussianReal m v) :=
  hasFiniteMoment_iff_memLp_id.2 (memLp_id_gaussianReal' p hp)

/-- The `1`-Wasserstein distance from a Gaussian law to the unit mass at its mean is its mean
absolute deviation: `W₁(δ_m, N(m, v)) = E|X - m| = √(2v/π)`. -/
theorem wassersteinEDist_dirac_gaussianReal (m : ℝ) (v : ℝ≥0) :
    wassersteinEDist 1 (Measure.dirac m) (gaussianReal m v) = ENNReal.ofReal √(2 * v / π) := by
  have hint : Integrable (fun x : ℝ => |x - m|) (gaussianReal m v) :=
    ((memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).sub (integrable_const m)).abs
  have habs : ∫ x, |x - m| ∂gaussianReal m v = √(2 * v / π) :=
    HasLaw.id.integral_abs_sub_gaussianReal
  rw [wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_one_eq_lintegral_eNorm (measurable_edist_right (x := m)).aestronglyMeasurable, ← habs,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x => abs_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [eNorm_eq_self, edist_dist, Real.dist_eq, abs_sub_comm]

/-- The Rademacher law, with masses `1/2` at `±1`, is at `1`-Wasserstein distance
`E | |X| - 1 |` from a centred Gaussian law `X ∼ N(0, v)`, for every `v`. -/
theorem wassersteinEDist_rademacherMeasure_gaussianReal (v : ℝ≥0) :
    wassersteinEDist 1 Probability.rademacherMeasure (gaussianReal 0 v) =
      ENNReal.ofReal (∫ x, |(|x| - 1)| ∂gaussianReal 0 v) :=
  wassersteinEDist_rademacherMeasure_of_isNegInvariant
    (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 v)

/-- Every measure `μ` on `ℝ` is at `1`-Wasserstein distance at least
`E|X| - ∫ |x| dμ = √(2v/π) - ∫ |x| dμ` from a centred Gaussian law `X ∼ N(0, v)`, by
Kantorovich–Rubinstein weak duality with the `1`-Lipschitz function `|x|`. If `|x|` is not
`μ`-integrable, the distance is infinite. -/
theorem ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal (μ : Measure ℝ) (v : ℝ≥0) :
    ENNReal.ofReal (√(2 * v / π) - ∫ x, |x| ∂μ) ≤ wassersteinEDist 1 μ (gaussianReal 0 v) := by
  by_cases hW : wassersteinEDist 1 μ (gaussianReal 0 v) = ∞
  · simp [hW]
  rw [wassersteinEDist_comm measurable_edist] at hW
  have := isProbabilityMeasure_right_of_wassersteinEDist_ne_top hW
  have hμ : Integrable (fun x => |x|) μ :=
    (memLp_one_iff_integrable.1 <| hasFiniteMoment_iff_memLp_id.1 <|
      (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 v)).2 hW).abs
  have hlip : LipschitzWith 1 (fun x : ℝ => -|x|) := by
    simp_rw [← Real.norm_eq_abs]
    exact lipschitzWith_one_norm.neg
  have hd := ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hμ.neg
    (Probability.integrable_abs_gaussianReal 0 v).neg
  rwa [integral_neg, integral_neg, Probability.integral_abs_gaussianReal, neg_sub_neg] at hd

/-- A probability measure `μ` on `ℝ` with a finite first moment is at `1`-Wasserstein distance at
most `E|X| + ∫ |x| dμ = √(2v/π) + ∫ |x| dμ` from a centred Gaussian law `X ∼ N(0, v)`, by the
triangle inequality through the unit mass at `0`. -/
theorem wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x => x) μ) (v : ℝ≥0) :
    wassersteinEDist 1 μ (gaussianReal 0 v) ≤ ENNReal.ofReal (√(2 * v / π) + ∫ x, |x| ∂μ) := by
  have h0 : wassersteinEDist 1 μ (Measure.dirac 0) = ENNReal.ofReal (∫ x, |x| ∂μ) := by
    rw [wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hμ.abs (.of_forall fun x => abs_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [eNorm_eq_self, edist_dist, Real.dist_eq, sub_zero]
  refine (wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac 0) _).trans_eq ?_
  rw [h0, wassersteinEDist_dirac_gaussianReal, add_comm,
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (integral_nonneg fun x => abs_nonneg _)]

end TauCeti
