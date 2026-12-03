/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Lattice.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Spans of two-point lattice laws

A two-point law `Ber(m a, k a, q)` on `ℝ≥0` whose atoms are multiples of a positive step `a` has
span `a`. A span carrying positive mass is the greatest span, so for `q < 1` the law of
increments equal to `2a` with probability `q` and `a` otherwise has greatest span `a`, and the
lattice renewal theorem applies with span `a`. For `q = 1` this law is the point mass at `2a`,
whose greatest span is `2a`.

## Main results

* `TauCeti.Probability.isLatticeSpan_bernoulliMeasure_natCast_mul` — for a positive `a` the law
  `Ber(m a, k a, q)` has span `a`.
* `TauCeti.Probability.isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul` — for `q < 1` the
  greatest span of `Ber(2a, a, q)` is `a`.

## References

* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, 2025, Theorem 5.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {q : unitInterval} {a : ℝ≥0}

/-- For a positive step `a`, a two-point law `Ber(m a, k a, q)` on multiples of `a` has span
`a`. -/
theorem isLatticeSpan_bernoulliMeasure_natCast_mul (m k : ℕ) (ha : 0 < a) :
    (bernoulliMeasure ((m : ℝ≥0) * a) ((k : ℝ≥0) * a) q).IsLatticeSpan a :=
  ⟨ha, mem_ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem q
    (countable_range _).measurableSet.compl (fun h ↦ h ⟨m, rfl⟩) fun h ↦ h ⟨k, rfl⟩)⟩

/-- For a positive step `a` and `q < 1`, the law of increments equal to `2a` with probability `q`
and `a` otherwise has greatest span `a`. For `q = 1` it is the point mass at `2a`, whose greatest
span is `2a`. -/
theorem isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul (ha : 0 < a)
    (hq : (q : ℝ) < 1) :
    IsGreatest {b | (bernoulliMeasure (2 * a) a q).IsLatticeSpan b} a := by
  have hspan : (bernoulliMeasure (2 * a) a q).IsLatticeSpan a := by
    simpa using isLatticeSpan_bernoulliMeasure_natCast_mul (q := q) 2 1 ha
  exact hspan.isGreatest_of_measure_singleton_pos
    (pos_iff_ne_zero.2 (bernoulliMeasure_singleton_right_ne_zero hq))

end TauCeti.Probability
