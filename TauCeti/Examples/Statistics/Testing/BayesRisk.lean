/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.Testing.BayesRisk
import TauCeti.Statistics.Testing.Affinity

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

/-- The Bernoulli law with mass `p` at `true` as a `boolMeasure`. -/
private theorem bernoulliMeasure_true_false_eq_boolMeasure (p : I) :
    bernoulliMeasure true false p = boolMeasure (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) := by
  ext
  · rw [boolMeasure_apply_false, ← ofReal_measureReal]
    simp
  · rw [boolMeasure_apply_true, ← ofReal_measureReal]
    simp

/-- The Bayes risk of the test between two Bernoulli laws. -/
theorem bayesBinaryRisk_bernoulliMeasure (p q : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure (ENNReal.ofReal a) (ENNReal.ofReal b)) =
        ENNReal.ofReal (min (a * (1 - p)) (b * (1 - q)) + min (a * p) (b * q)) := by
  have h (c d : ℝ≥0∞) :
      boolMeasure c d = (boolMeasure 1 1).withDensity fun x ↦ if x then d else c := by simp
  have h_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ min (a * c) (b * d) :=
    le_min (mul_nonneg ha hc) (mul_nonneg hb hd)
  rw [bernoulliMeasure_true_false_eq_boolMeasure, bernoulliMeasure_true_false_eq_boolMeasure,
    h (.ofReal (1 - p)), h (.ofReal (1 - q)),
    bayesBinaryRisk_withDensity _ .of_discrete .of_discrete,
    ENNReal.ofReal_add (h_nonneg (one_sub_nonneg p) (one_sub_nonneg q))
      (h_nonneg (nonneg p) (nonneg q))]
  simp [ENNReal.ofReal_min, ENNReal.ofReal_mul, ha, hb]

/-- For the weights `(1, 1)`, the Bayes risk of the test between the Bernoulli laws with parameters
`1/2` and `1/4` is `3/4`. -/
example (p q : I) (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure 1 1) = ENNReal.ofReal (3 / 4) := by
  have h := bayesBinaryRisk_bernoulliMeasure p q zero_le_one zero_le_one
  rw [ENNReal.ofReal_one] at h
  rw [h, hp, hq]
  norm_num

/-- For the weights `(1, 3)`, the Bayes risk of the test between the Bernoulli laws with parameters
`1/2` and `1/4` is `1`. This is the risk of the test that always answers `true`. -/
example (p q : I) (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure 1 3) = 1 := by
  have h := bayesBinaryRisk_bernoulliMeasure p q zero_le_one zero_le_three
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  rw [h, hp, hq]
  norm_num

/-- For two probability measures and the weights `(1, 1)`, the Bayes risk is the testing
affinity. -/
example {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (bayesBinaryRisk P Q (boolMeasure 1 1)).toReal = 1 - tvDist P Q / 2 := by
  rw [← iInf_kernel_test_eq_one_sub_tvDist, bayesBinaryRisk_eq_iInf_kernel, iInf_subtype',
    ENNReal.toReal_iInf]
  · refine iInf_congr fun κ ↦ ?_
    have := κ.property
    simp [measureReal_def, ENNReal.toReal_add]
  · intro κ
    have := κ.property
    simp

end TauCeti
