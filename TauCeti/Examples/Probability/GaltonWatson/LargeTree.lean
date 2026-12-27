/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LargeTree

/-!
# Examples: from the heights of a forest to the heights of one large tree

Let `ν` be a critical offspring law of finite variance `σ² > 0`, and let `S` be the walk of a
sequence of independent letters of law `ν`, `I` its running minimum and `H` its height process.
Suppose that the probability that `|H k - (2 / σ²) (S k - I k)| > ε √n` for some `k < 2 n` tends to
`0`. Then the same holds for one large tree, for which the running minimum is `0`:

* for `k < n`, for the tree conditioned to have at least `n` vertices;
* for `k ≤ a n` with `a < 1`, for the tree conditioned to have exactly `n` vertices.

The estimate for the forest is a hypothesis of both examples.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory TauCeti
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLargeTree

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- If the height process of the forest is close to `(2 / σ²) (S - I)` before time `2 n`, at scale
`√n` and in probability, then, conditionally on `S` being nonnegative before time `n`, it is close
to `(2 / σ²) S` before time `n`. -/
example (hcrit : ν.offspringMean = 1) (hσ : Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0) {ε : ℝ}
    (hforest : Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k < 2 * n,
      ε * √n < |forestHeight x k - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
      {x | ∃ k < n, ε * √n <
        |forestHeight x k - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * forestWalk x k|}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_cond_forestHeight_sub_le hcrit.ge
    (memLp_two_of_variance_ne_zero .of_discrete hσ)
  have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hforest (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ hC n _ _

/-- If the height process of the forest is close to `(2 / σ²) (S - I)` before time `2 n`, at scale
`√n` and in probability, then the height function of the tree conditioned to have `n` vertices is
close to `2 / σ²` times its Łukasiewicz path up to time `a n`, for `a < 1`. -/
example (hcrit : ν.offspringMean = 1) (hσ : Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0) {a ε : ℝ}
    (ha : a < 1)
    (hforest : Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k < 2 * n,
      ε * √n < |forestHeight x k - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ν.sizeConditionedLaw n {t | ∃ k : ℕ, (k : ℝ) ≤ a * n ∧ ε * √n <
      |(t.heights.getD k 0 : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * t.degrees.lukasiewiczPath k|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_sizeConditionedLaw_heights_sub_le hcrit
    (memLp_two_of_variance_ne_zero .of_discrete hσ) ha
  have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hforest (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ hC n _ _

end TauCeti.Examples.GaltonWatsonLargeTree
