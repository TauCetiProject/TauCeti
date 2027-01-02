/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# The Rademacher law is not Gaussian

A Gaussian law on `ℝ` is a point mass or has full support, and the support of the law of a fair
random sign is `{-1, 1}`. So a fair random sign is the simplest variable with moments of every
order that is not normal. It serves as a counterexample when a hypothesis of a characterization of
the normal law is dropped.

## Main results

* `TauCeti.Probability.not_isGaussian_rademacherMeasure`: the Rademacher law is not Gaussian.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The law of a fair random sign is not Gaussian. -/
theorem not_isGaussian_rademacherMeasure : ¬ IsGaussian rademacherMeasure := by
  intro h
  have hs := h.support_eq_univ_iff
  rw [support_rademacherMeasure] at hs
  have h0 : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := hs.2 (nontrivial_pair (by norm_num)) ▸ mem_univ 0
  norm_num at h0

end TauCeti.Probability
