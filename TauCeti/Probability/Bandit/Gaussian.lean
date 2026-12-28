/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Gaussian bandits

The Gaussian bandit `TauCeti.Bandit.gaussianBandit μ v` on the arms `ι` draws the reward of the
arm `a` from the real Gaussian law `gaussianReal (μ a) v`, with mean `μ a` and a variance `v`
common to all arms. It is the standard family of bandits on which minimax lower bounds on the
regret are proved: its arms are sub-Gaussian with variance proxy `v`, so the regret upper bounds
for sub-Gaussian bandits apply to it, and the relative entropy between two of its arms of the
same nonzero variance `v` is explicit, `(m - m') ^ 2 / (2 v)`.

## Main definitions

* `TauCeti.Bandit.gaussianBandit μ v`: the Gaussian bandit with mean vector `μ` and variance `v`.

## Main statements

* `TauCeti.Bandit.mean_gaussianBandit`, `TauCeti.Bandit.gap_gaussianBandit`: its means are `μ`,
  and its gaps are `max_b μ b - μ a`.
* `TauCeti.Bandit.hasSubgaussianMGF_sub_mean_gaussianBandit`: it is a `v`-sub-Gaussian bandit.
* `TauCeti.Bandit.gaussianBandit_zero`: for `v = 0` its arms are the Dirac laws at the means.
* `TauCeti.Bandit.klDiv_gaussianBandit`: for `v ≠ 0`, the relative entropy between the arms `a` of
  `gaussianBandit μ v` and `gaussianBandit μ' v` is `(μ a - μ' a) ^ 2 / (2 v)`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Section 15.2.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Bandit

variable {ι : Type*} (μ : ι → ℝ) (v : ℝ≥0) (a : ι)

/-- The Gaussian bandit with mean vector `μ` and common variance `v`: the reward law of the arm
`a` is the real Gaussian law `gaussianReal (μ a) v`. -/
def gaussianBandit : ι → ProbabilityMeasure ℝ :=
  fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure

/-- The reward law of the arm `a` of the Gaussian bandit is `gaussianReal (μ a) v`. -/
@[simp]
theorem gaussianBandit_apply : (gaussianBandit μ v a : Measure ℝ) = gaussianReal (μ a) v :=
  (rfl)

/-- Every arm of a Gaussian bandit has a finite mean. -/
theorem integrable_id_gaussianBandit :
    Integrable (fun x ↦ x) (gaussianBandit μ v a : Measure ℝ) := by
  rw [gaussianBandit_apply]
  exact (memLp_id_gaussianReal 1).integrable le_rfl

/-- The mean reward of the arm `a` of the Gaussian bandit with mean vector `μ` is `μ a`. -/
@[simp]
theorem mean_gaussianBandit : mean (gaussianBandit μ v) a = μ a := by
  rw [mean_def, gaussianBandit_apply, integral_id_gaussianReal]

/-- The gap of the arm `a` of the Gaussian bandit with mean vector `μ` is `max_b μ b - μ a`,
whatever the variance. -/
@[simp]
theorem gap_gaussianBandit [Fintype ι] [Nonempty ι] :
    gap (gaussianBandit μ v) a = univ.sup' univ_nonempty μ - μ a := by
  rw [gap_def, show mean (gaussianBandit μ v) = μ from funext (mean_gaussianBandit μ v)]

/-- The Gaussian bandit of variance `v` is `v`-sub-Gaussian: every arm, centred at its mean, has
a `v`-sub-Gaussian moment-generating function. -/
theorem hasSubgaussianMGF_sub_mean_gaussianBandit :
    HasSubgaussianMGF (fun x ↦ x - mean (gaussianBandit μ v) a) v
      (gaussianBandit μ v a : Measure ℝ) := by
  rw [mean_gaussianBandit, gaussianBandit_apply]
  exact hasSubgaussianMGF_sub_gaussianReal (μ a) v

/-- The Gaussian bandit of variance `0` is the bandit of the Dirac laws at the means. -/
theorem gaussianBandit_zero : gaussianBandit μ 0 = fun a ↦ diracProba (μ a) := by
  ext1 a
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [gaussianBandit_apply, gaussianReal_zero_var, diracProba_toMeasure]

variable {v} in
/-- For a nonzero variance `v`, the relative entropy between the arms `a` of the Gaussian bandits
of variance `v` with mean vectors `μ` and `μ'` is `(μ a - μ' a) ^ 2 / (2 v)`. -/
theorem klDiv_gaussianBandit (μ' : ι → ℝ) (hv : v ≠ 0) :
    InformationTheory.klDiv (gaussianBandit μ v a : Measure ℝ) (gaussianBandit μ' v a) =
      ENNReal.ofReal ((μ a - μ' a) ^ 2 / (2 * v)) := by
  rw [gaussianBandit_apply, gaussianBandit_apply, Real.klDiv_gaussianReal _ _ hv]

end TauCeti.Bandit
