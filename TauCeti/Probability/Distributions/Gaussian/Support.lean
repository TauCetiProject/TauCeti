/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Cdf

/-!
# Topological support of real Gaussian measures

This file identifies the support of `ProbabilityTheory.gaussianReal` at every variance. A
nondegenerate real Gaussian has full support, while the zero-variance law is supported at its
mean. At every variance, a real Gaussian almost surely avoids each point other than its mean.

## Main results

* `TauCeti.Probability.support_gaussianReal`: the support of `gaussianReal m v`.
* `TauCeti.Probability.ae_gaussianReal_ne`: `y ≠ x` for almost every `y` under
  `gaussianReal m v` when `x ≠ m`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- The support of `gaussianReal m v` is all of `ℝ` at nonzero variance and the singleton
containing its mean at zero variance. -/
@[simp]
theorem support_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).support = if v = 0 then {m} else univ := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, Measure.support_dirac]
  · simp only [hv, ite_false]
    exact Measure.support_eq_univ_of_strictMono_cdf _ (strictMono_cdf_gaussianReal m hv)

/-- A real Gaussian almost surely avoids every point `x` other than its mean, at every variance
(at variance `0` it is the Dirac mass at the mean). -/
theorem ae_gaussianReal_ne {m x : ℝ} (hx : x ≠ m) (v : ℝ≥0) :
    ∀ᵐ y ∂gaussianReal m v, y ≠ x := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    exact (ae_dirac_iff (measurableSet_singleton x).compl).mpr hx.symm
  · exact (gaussianReal_absolutelyContinuous m hv).ae_le (ae_iff.mpr (by simp))

end TauCeti.Probability
