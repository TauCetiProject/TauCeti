/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.IntegerSpan
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Examples of integer laws of maximal span `d`

* The Rademacher-type law `Ber(1, -1, p)` on `{-1, 1}` with `0 < p < 1` has maximal span `2`, on
  the coset `1 + 2ℤ` and on the same coset written `-1 + 2ℤ`. It has no maximal span `1`, for any
  offset.
* The uniform law on `{0, 2, 3}` has maximal span `1` on `ℤ`.
* A law carried by the odd integers with atoms at `1` and `3`, such as the law of the first time
  at which the simple random walk reaches `1`, has maximal span `2` on `1 + 2ℤ`.
-/

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.Examples.IntegerSpan

variable {p : I}

/-- For `0 < p < 1`, the law `Ber(1, -1, p)` has maximal span `2` on `1 + 2ℤ` and on `-1 + 2ℤ`,
and no maximal span `1`. -/
example (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (c : ℤ) :
    (Ber((1 : ℤ), -1, p)).HasMaximalSpan 1 2 ∧ (Ber((1 : ℤ), -1, p)).HasMaximalSpan (-1) 2 ∧
      ¬ (Ber((1 : ℤ), -1, p)).HasMaximalSpan c 1 := by
  have h : (Ber((1 : ℤ), -1, p)).HasMaximalSpan 1 2 :=
    hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero (k := -1)
      two_pos (bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
        (by norm_num) (by norm_num))
      (bernoulliMeasure_singleton_right_ne_zero hp₁)
      (by
        rw [show (-1 : ℤ) + ((2 : ℕ) : ℤ) = 1 by norm_num]
        exact bernoulliMeasure_singleton_left_ne_zero hp₀)
  exact ⟨h, h.hasMaximalSpan_iff_eq_and_dvd_sub.2 ⟨rfl, by norm_num⟩,
    fun h₁ ↦ absurd (h.span_eq h₁) (by norm_num)⟩

/-- The uniform law on `{0, 2, 3}` has maximal span `1` on `ℤ`. -/
example : (uniformOn ({0, 2, 3} : Set ℤ)).HasMaximalSpan 0 1 :=
  hasMaximalSpan_one_iff.2 <|
    hasMaximalSpanOne_of_measure_singleton_ne_zero_of_measure_singleton_add_one_ne_zero (k := 2)
      (by simp [uniformOn_eq_zero_iff (Set.toFinite _)])
      (by norm_num [uniformOn_eq_zero_iff (Set.toFinite _)])

/-- A law carried by the odd integers with atoms at `1` and `3` has maximal span `2` on
`1 + 2ℤ`. -/
example {μ : Measure ℤ} (hodd : μ {k : ℤ | ¬ (2 : ℤ) ∣ k - 1} = 0) (h₁ : μ {1} ≠ 0)
    (h₃ : μ {3} ≠ 0) : μ.HasMaximalSpan 1 2 :=
  hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero (k := 1) two_pos
    (by exact_mod_cast hodd) h₁ (by rwa [show (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 by norm_num])

end TauCeti.Examples.IntegerSpan
