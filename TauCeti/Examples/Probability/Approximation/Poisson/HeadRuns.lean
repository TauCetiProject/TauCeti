/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.HeadRuns
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Checks for the Poisson approximation of the number of head runs

For `n` independent tosses with head probability `p`, the bound of
`TauCeti.Probability.tvDist_headRunCount_le` on the distance between the law of the number of runs
of at least `k` heads, where `1 ≤ k ≤ n`, and the Poisson law with the same mean
`λ = p^k ((n - k) (1 - p) + 1)` is compared with the exact distance in two cases.

* `k = n`: the count is the indicator that all tosses are heads, `λ = p^n`, and the distance is
  `2 p^n (1 - e^(-p^n))` (`tvDist_headRunCount_self`). The bound is `2 n + 2` times the distance.
* `p = 1`: the tosses are all heads, so there is one run, `λ = 1`, and the distance is
  `2 (1 - e^(-1))` for every `k` with `1 ≤ k ≤ n` (`tvDist_headRunCount_one`), less than the
  bound.

The count records each run once, at its start: the tosses `HHHTHH` have two runs of at least two
heads, although three positions start a window of two heads.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability

namespace TauCeti.Examples.PoissonHeadRuns

/-- The tosses `HHHTHH` have two runs of at least two heads. -/
example : headRunCount 2 ![true, true, true, false, true, true] = 2 := by
  rw [headRunCount_def]
  simp only [isHeadRunStart_iff]
  decide

/-- In the tosses `HHHTHH`, three positions start a window of two heads: counting windows
instead of runs counts the run `HHH` twice. -/
example : (Finset.univ.filter fun i : Fin 5 ↦
    ![true, true, true, false, true, true] i.castSucc = true ∧
      ![true, true, true, false, true, true] i.succ = true).card = 3 := by
  decide

variable {n : ℕ} [NeZero n] (p : I)

/-- The number of runs of at least `n` heads in `n` tosses is a Bernoulli variable with success
probability `p^n`. -/
theorem map_headRunCount_self :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headRunCount n) =
      bernoulliMeasure (1 : ℕ) 0 (p ^ n) := by
  have hcount : (headRunCount n : (Fin n → Bool) → ℕ) = Set.indicator {fun _ ↦ true} 1 := by
    funext y
    simp [headRunCount_self, Set.indicator_apply, funext_iff]
  rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext (by simp)

/-- **Runs of the full length.** For `k = n` the mean of the number of runs is `λ = p^n`, and its
law is at distance exactly `2 p^n (1 - e^(-p^n))` from the Poisson law with this mean. -/
theorem tvDist_headRunCount_self :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headRunCount n))
        (poissonMeasure (unitInterval.toNNReal (p ^ n))) =
      2 * ((p : ℝ) ^ n * (1 - Real.exp (-(p : ℝ) ^ n))) := by
  rw [map_headRunCount_self, tvDist_bernoulliMeasure_poissonMeasure, Set.Icc.coe_pow]

/-- For `k = n` the bound of `TauCeti.Probability.tvDist_headRunCount_le`, with `λ = p^n`, is
`2 n + 2` times the exact distance. -/
example :
    2 * (1 - Real.exp (-(p : ℝ) ^ n)) *
        ((p : ℝ) ^ n * (2 * n + 1) / ((n : ℝ) - n + 1) + (p : ℝ) ^ n) =
      (2 * n + 2) *
        tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headRunCount n))
          (poissonMeasure (unitInterval.toNNReal (p ^ n))) := by
  rw [tvDist_headRunCount_self, sub_self, zero_add, div_one]
  ring

/-- **Tosses that are always heads.** For `p = 1` and `k ≤ n` there is exactly one run, and its
law is at distance `2 (1 - e^(-1))` from the Poisson law with mean `1`. -/
theorem tvDist_headRunCount_one {k : ℕ} (hkn : k ≤ n) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false 1).map (headRunCount k))
        (poissonMeasure 1) = 2 * (1 - Real.exp (-1)) := by
  simp [Measure.map_dirac, headRunCount_const_true hkn, poissonMeasure_real_singleton]

/-- For `p = 1`, where `λ = 1`, the bound of `TauCeti.Probability.tvDist_headRunCount_le` is
larger than the exact distance. -/
example {k : ℕ} (hkn : k ≤ n) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false 1).map (headRunCount k))
        (poissonMeasure 1) <
      2 * (1 - Real.exp (-1)) * (1 * (2 * k + 1) / ((n : ℝ) - k + 1) + 1 ^ k) := by
  rw [tvDist_headRunCount_one hkn, one_pow]
  have h1 : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have h2 : (0 : ℝ) < n - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have h3 : 0 < 1 * (2 * (k : ℝ) + 1) / ((n : ℝ) - k + 1) := by positivity
  nlinarith

end TauCeti.Examples.PoissonHeadRuns
