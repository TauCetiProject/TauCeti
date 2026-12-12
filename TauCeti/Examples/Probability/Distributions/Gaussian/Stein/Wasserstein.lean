/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Cauchy
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Checks for the Wasserstein bound through the Stein class

Let `γ = gaussianReal 0 1`. The bound
`W₁(μ, γ) ≤ ⨆ f ∈ steinClass, |∫ (f′(x) - x f(x)) dμ(x)|` of
`TauCeti.Probability.wassersteinEDist_le_iSup_steinClass` is tested on two laws.

* The unit mass at `0`: `W₁(δ₀, γ) = E|Z| = √(2/π)`, and the Stein operator integrates to `f′(0)`,
  which is at most `√(2/π)` on the Stein class. So the bound holds with equality, and both sides
  are `√(2/π)`.
* A Cauchy law of positive scale has no finite first moment, so the supremum over the Stein class
  is infinite, and so is its `W₁` distance from `γ`.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SteinWasserstein

/-- **The unit mass at `0`: the bound through the Stein class is an equality.** Both sides are
`E|Z| = √(2/π)`: the Stein operator integrates to `f′(0)` against the unit mass, and
`|f′(0)| ≤ √(2/π)` on the Stein class. -/
example :
    wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (gaussianReal 0 1) = ENNReal.ofReal √(2 / π) ∧
      ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂Measure.dirac (0 : ℝ)‖ₑ =
        ENNReal.ofReal √(2 / π) := by
  have hW : wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (gaussianReal 0 1) =
      ENNReal.ofReal √(2 / π) := by
    rw [wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
    have hint : Integrable (fun y : ℝ => |y|) (gaussianReal 0 1) :=
      (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).abs
    have habs := integral_abs_gaussianReal 1
    rw [NNReal.coe_one, mul_one] at habs
    rw [← habs, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y => abs_nonneg y)]
    refine lintegral_congr fun y => ?_
    simp [edist_dist, Real.dist_eq]
  refine ⟨hW, le_antisymm (iSup₂_le fun f hf => ?_) (hW ▸ wassersteinEDist_le_iSup_steinClass _)⟩
  rw [integral_dirac, zero_mul, sub_zero, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((mem_steinClass.1 hf).2.2.1 0)

/-- **A Cauchy law of positive scale.** It has no finite first moment, so the supremum of the
Stein operator over the Stein class is infinite. -/
example (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂cauchyMeasure m s‖ₑ = ∞ :=
  iSup_steinClass_eq_top_of_not_hasFiniteMoment (by simpa using hs)

end TauCeti.Examples.SteinWasserstein
