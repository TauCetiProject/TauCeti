/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Testing.BayesRisk

/-!
# Examples of Bayes risks of tests between two measures

For the laws on `Bool` with masses `1/2` and `1/4` at `true`, the Bayes risk is `3/4` for the
weights `(1, 1)`. For the weights `(1, 3)` it is `1`, the risk of the test that always answers
`true`: the observation is worthless although the two laws differ.
-/

public section

open MeasureTheory

open scoped ENNReal NNReal

namespace TauCeti

/-- The Bayes risk of the test between the laws with masses `1/2` and `1/4` at `true`, for finite
weights `a` and `b`. -/
theorem bayesBinaryRisk_half_quarter (a b : ℝ≥0) :
    Measure.bayesBinaryRisk (boolMeasure (1 / 2) (1 / 2)) (boolMeasure (3 / 4) (1 / 4))
      (boolMeasure a b) =
        (min (a * (1 / 2)) (b * (3 / 4)) + min (a * (1 / 2)) (b * (1 / 4)) : ℝ≥0) := by
  simp [Measure.bayesBinaryRisk_boolMeasure]

/-- For the weights `(1, 1)`, the Bayes risk is `3/4`. -/
example : Measure.bayesBinaryRisk (boolMeasure (1 / 2) (1 / 2)) (boolMeasure (3 / 4) (1 / 4))
    (boolMeasure 1 1) = (3 / 4 : ℝ≥0) := by
  have h := bayesBinaryRisk_half_quarter 1 1
  rw [ENNReal.coe_one] at h
  rw [h, ENNReal.coe_inj]
  refine NNReal.eq ?_
  push_cast
  norm_num

/-- For the weights `(1, 3)`, the Bayes risk is `1`. This is the risk of the test that always
answers `true`. -/
example : Measure.bayesBinaryRisk (boolMeasure (1 / 2) (1 / 2)) (boolMeasure (3 / 4) (1 / 4))
    (boolMeasure 1 3) = 1 := by
  have h := bayesBinaryRisk_half_quarter 1 3
  rw [ENNReal.coe_one, ENNReal.coe_ofNat] at h
  rw [h, ENNReal.coe_eq_one]
  refine NNReal.eq ?_
  push_cast
  norm_num

end TauCeti
