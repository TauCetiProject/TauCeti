/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Mixing distances and the centred powers of the transition matrix

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and `π` a
probability with stationary matrix `Π`. The entries of `P ^ t - Π` are at most the distance to
stationarity `d(t)`; for a function `f` of oscillation at most `c`, `(P ^ t - Π) f` is at most
`c d(t)` and the oscillation of `P ^ t f` is at most `c D(t)`, with `D(t)` the distance between
starts.

## Main results

* `ProbabilityTheory.Kernel.abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le`:
  `|(P ^ t - Π) x y| ≤ d(t)`.
* `ProbabilityTheory.Kernel.abs_transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply_le`:
  `|((P ^ t - Π) f) x| ≤ c d(t)`.
* `ProbabilityTheory.Kernel.abs_transitionMatrix_pow_mulVec_sub_le`:
  `|(P ^ t f) x - (P ^ t f) y| ≤ c D(t)`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [DecidableEq S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- The entries of `P ^ t - Π` are at most the distance to stationarity `d(t)`. -/
theorem abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le (t : ℕ) (x y : S) :
    |(κ.transitionMatrix ^ t - π.stationaryMatrix) x y| ≤ κ.tvToStationary π t := by
  rw [transitionMatrix_pow_sub_stationaryMatrix_apply]
  exact (abs_measureReal_sub_le_tvDist_div_two (by simp) _).trans
    (κ.tvDist_pow_apply_div_two_le_tvToStationary x)

/-- For `f` of oscillation at most `c`, `|(P ^ t - Π) f| ≤ c d(t)`. -/
theorem abs_transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply_le {f : S → ℝ} {c : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c) (t : ℕ) (x : S) :
    |((κ.transitionMatrix ^ t - π.stationaryMatrix) *ᵥ f) x| ≤ c * κ.tvToStationary π t := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf x x)
  rw [transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply]
  exact (abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le (by simp)
    (measurable_of_finite f).aestronglyMeasurable (measurable_of_finite f).aestronglyMeasurable
    hf).trans
    (mul_le_mul_of_nonneg_left (κ.tvDist_pow_apply_div_two_le_tvToStationary x) hc)

/-- For `f` of oscillation at most `c`, `|(P ^ t f) x - (P ^ t f) y| ≤ c D(t)`. -/
theorem abs_transitionMatrix_pow_mulVec_sub_le {f : S → ℝ} {c : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c) (t : ℕ) (x y : S) :
    |(κ.transitionMatrix ^ t *ᵥ f) x - (κ.transitionMatrix ^ t *ᵥ f) y| ≤
      c * κ.tvBetweenStarts t := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf x x)
  rw [← transitionMatrix_pow, transitionMatrix_mulVec]
  exact (abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le (by simp)
    (measurable_of_finite f).aestronglyMeasurable (measurable_of_finite f).aestronglyMeasurable
    hf).trans
    (mul_le_mul_of_nonneg_left (κ.tvDist_pow_apply_div_two_le_tvBetweenStarts x y) hc)

end ProbabilityTheory.Kernel
