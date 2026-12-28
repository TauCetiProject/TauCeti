/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Markov.Property

/-!
# A process which remembers its initial value

Let `ε` be a fair random sign, and let `X 0 = ε`, `X 1 = 0` and `X 2 = ε`. Given `X 0` and `X 1`,
the value `X 2` is known, but given `X 1` alone it is a fair sign. So `X` does not have the Markov
property.

The example shows that the Markov property is about all finite histories. The dependence of `X 2` on
`X 0` is not visible in the conditional law of `X 2` given `X 1`.

## Main results

* `TauCeti.Examples.MarkovProperty.condExp_signProcess_past`: the conditional probability of
  `X 2 = 1` given `X 0` and `X 1` is the indicator of `X 0 = 1`.
* `TauCeti.Examples.MarkovProperty.condExp_signProcess_present`: the conditional probability of
  `X 2 = 1` given `X 1` is the probability of `ε = 1`, which is `1 / 2` for a fair sign.
* `TauCeti.Examples.MarkovProperty.not_isMarkovProcess_signProcess`: `X` is not a Markov process.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.5, for the Markov property.
-/

public section

open MeasureTheory Set TauCeti.Probability

namespace TauCeti.Examples.MarkovProperty

variable {Ω : Type*}

/-- The process which is `0` at time `1` and equal to the random variable `ε` at all other times. -/
def signProcess (ε : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := if n = 1 then 0 else ε ω

/-- At time `1` the process is `0`. -/
@[simp]
theorem signProcess_one (ε : Ω → ℝ) : signProcess ε 1 = 0 := by
  ext ω
  simp [signProcess]

/-- At every time other than `1` the process is equal to `ε`. -/
@[simp]
theorem signProcess_of_ne_one (ε : Ω → ℝ) {n : ℕ} (hn : n ≠ 1) : signProcess ε n = ε := by
  ext ω
  simp [signProcess, hn]

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ε : Ω → ℝ}

/-- If `ε` is measurable, the process is measurable at every time. -/
theorem measurable_signProcess (hε : Measurable ε) (n : ℕ) : Measurable (signProcess ε n) := by
  rcases eq_or_ne n 1 with rfl | hn
  · rw [signProcess_one]
    exact measurable_zero
  · rwa [signProcess_of_ne_one ε hn]

/-- Let `ε` be measurable and the measure finite. Given the values at the times `0` and `1`, the
conditional probability that the process is `1` at time `2` is the indicator of the event that it is
`1` at time `0`. -/
theorem condExp_signProcess_past [IsFiniteMeasure P] (hε : Measurable ε) :
    P[(signProcess ε 2 ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ r ∈ ({0, 1} : Finset ℕ), MeasurableSpace.comap (signProcess ε r) inferInstance] =
      (signProcess ε 0 ⁻¹' {1}).indicator fun _ ↦ 1 := by
  have h0 : signProcess ε 0 = ε := by simp
  have h2 : signProcess ε 2 = ε := by simp
  rw [h0, h2]
  refine condExp_of_stronglyMeasurable
    (iSup₂_le fun r _ ↦ (measurable_signProcess hε r).comap_le) ?_
    ((integrable_const 1).indicator (hε (measurableSet_singleton 1)))
  refine stronglyMeasurable_const.indicator (le_iSup₂_of_le (f := fun r (_ : r ∈ _) ↦
    MeasurableSpace.comap (signProcess ε r) inferInstance) 0 (by simp) le_rfl _ ?_)
  exact ⟨{1}, measurableSet_singleton 1, by rw [h0]⟩

/-- Let `ε` be measurable. Given the value at time `1`, the conditional probability that the process
is `1` at time `2` is the probability of `ε = 1`. -/
theorem condExp_signProcess_present [IsProbabilityMeasure P] (hε : Measurable ε) :
    P[(signProcess ε 2 ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (signProcess ε 1) inferInstance] = fun _ ↦ P.real (ε ⁻¹' {1}) := by
  have hbot : MeasurableSpace.comap (signProcess ε 1) inferInstance = ⊥ := by
    rw [signProcess_one]
    exact MeasurableSpace.comap_const 0
  have h2 : signProcess ε 2 = ε := by simp
  rw [hbot, condExp_bot, h2, integral_indicator (hε (measurableSet_singleton 1)),
    setIntegral_const, smul_eq_mul, mul_one]

/-- **A process with a hidden memory.** Suppose that the probability of `ε = 1` is neither `0` nor
`1`, for example that `ε` is a fair random sign. The process which is `0` at time `1` and equal to
`ε` at all other times does not have the Markov property. -/
theorem not_isMarkovProcess_signProcess [IsProbabilityMeasure P] (h₀ : P.real (ε ⁻¹' {1}) ≠ 0)
    (h₁ : P.real (ε ⁻¹' {1}) ≠ 1) : ¬ IsMarkovProcess (signProcess ε) P := by
  intro hM
  have hε : Measurable ε := by simpa using hM.measurable 0
  have h2 := hM.condExp_indicator_finset (H := {0, 1}) (s := 1) (t := 2)
    ⟨by simp, by simp [upperBounds]⟩ one_lt_two (measurableSet_singleton (1 : ℝ))
  rw [condExp_signProcess_past hε, condExp_signProcess_present hε] at h2
  obtain ⟨ω, hω⟩ := h2.exists
  by_cases hω1 : ε ω = 1
  · exact h₁ (by simpa [indicator_apply, hω1] using hω.symm)
  · exact h₀ (by simpa [indicator_apply, hω1] using hω.symm)

end TauCeti.Examples.MarkovProperty
