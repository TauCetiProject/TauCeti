/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Poisson.Stein.Characterization

/-!
# Testing the Poisson Stein identity at one

The indicator of `{1}` alone rules out the point mass at `1` for every rate. Among Poisson
laws, the same test determines the rate: the Stein integral at rate `r` under `Po(s)` is
`exp (-s) * (r - s)`, including when either rate vanishes.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.PoissonStein

example (r : ℝ≥0) : Measure.dirac (1 : ℕ) ≠ poissonMeasure r := by
  let f := ({1} : Set ℕ).indicator (1 : ℕ → ℝ)
  have htest : (∫ k, ((r : ℝ) * f (k + 1) - (k : ℝ) * f k) ∂Measure.dirac 1) = -1 := by
    simp [f]
  intro h
  have hz := (eq_poissonMeasure_iff_integral_stein _ r).mp h f ⟨1, fun k ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)⟩
  exact (neg_ne_zero.mpr one_ne_zero) (htest.symm.trans hz)

example (r s : ℝ≥0) :
    (∫ k, ((r : ℝ) * ({1} : Set ℕ).indicator 1 (k + 1) -
      (k : ℝ) * ({1} : Set ℕ).indicator 1 k) ∂poissonMeasure s) = 0 ↔ r = s := by
  rw [integral_poissonStein_indicator_singleton (poissonMeasure s) r 0]
  simp [poissonMeasure_real_singleton, mul_comm (r : ℝ), ← mul_sub, sub_eq_zero]

end TauCeti.Examples.PoissonStein
