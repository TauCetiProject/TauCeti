/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Statistics.Testing.Affinity
import TauCeti.Statistics.Testing.Bernoulli

/-!
# Examples of Bayes risks of tests between two measures

For the Bernoulli laws with parameters `1/2` and `1/4`, the Bayes risk is `3/4` for the weights
`(1, 1)`. For the weights `(1, 3)` it is `1`, the risk of the test that always answers `true`:
the observation is worthless although the two laws differ. For two probability measures and the
weights `(1, 1)`, the Bayes risk is the testing affinity `1 - tvDist P Q / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

open scoped ENNReal

namespace TauCeti

/-- For the weights `(1, 1)`, the Bayes risk of the test between the Bernoulli laws with parameters
`1/2` and `1/4` is `3/4`. -/
example (p q : I) (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    Measure.bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure 1 1) = ENNReal.ofReal (3 / 4) := by
  have h := bayesBinaryRisk_bernoulliMeasure p q zero_le_one zero_le_one
  rw [ENNReal.ofReal_one] at h
  rw [h, hp, hq]
  norm_num

/-- For the weights `(1, 3)`, the Bayes risk of the test between the Bernoulli laws with parameters
`1/2` and `1/4` is `1`. This is the risk of the test that always answers `true`. -/
example (p q : I) (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    Measure.bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure 1 3) = 1 := by
  have h := bayesBinaryRisk_bernoulliMeasure p q zero_le_one zero_le_three
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  rw [h, hp, hq]
  norm_num

/-- For two probability measures and the weights `(1, 1)`, the Bayes risk is the testing
affinity. -/
example {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (P.bayesBinaryRisk Q (boolMeasure 1 1)).toReal = 1 - tvDist P Q / 2 := by
  rw [← iInf_kernel_test_eq_one_sub_tvDist, Measure.bayesBinaryRisk_eq_iInf_kernel, iInf_subtype',
    ENNReal.toReal_iInf]
  · refine iInf_congr fun κ ↦ ?_
    have := κ.property
    simp [measureReal_def, ENNReal.toReal_add]
  · intro κ
    have := κ.property
    simp

end TauCeti
