/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.StochasticIntegral.Basic

/-!
# Example: the compensated Poisson integral of an indicator

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration, and
let `A` be a measurable set of marks with `ν A < ∞`. The compensated integral of the indicator of
`(0, u] × A` is the centred count `N((0, u ∧ t] × A) - (u ∧ t) ν(A)` of the points with mark in `A`,
and its second moment at the time `t` is `(u ∧ t) ν(A)`, the variance of a Poisson count.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti.Examples.PoissonStochasticIntegral

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {A : Set E}

/-- The indicator of `(0, u] × A`, as a field that does not depend on the sample point, is
elementary. -/
theorem indicator_mem_elementaryField (hA : MeasurableSet A) (hνA : ν A ≠ ⊤) (u : ℝ≥0) :
    (fun s y (_ : Ω) ↦ (Ioc 0 u).indicator 1 s * A.indicator 1 y) ∈ elementaryField ℱ ν := by
  simpa only [mul_one] using
    elementaryField.step_mem (ℱ := ℱ) (r' := u) zero_le ⟨1, by simp⟩ measurable_const hA hνA
      (a := fun _ : Ω ↦ (1 : ℝ))

/-- The compensated sum of the indicator of `(0, u] × A` is the centred count of the points in
`(0, u ∧ t] × A`. -/
theorem compensatedSum_indicator [SFinite ν] (N : Ω → Measure (ℝ≥0 × E)) (hA : MeasurableSet A)
    (u t : ℝ≥0) (ω : Ω) :
    compensatedSum N ν (fun s y _ ↦ (Ioc 0 u).indicator 1 s * A.indicator 1 y) t ω =
      (N ω).real (Ioc 0 (min u t) ×ˢ A) - (min u t : ℝ≥0) * ν.real A := by
  simpa only [mul_one, one_mul, tsub_zero] using compensatedSum_step N 0 u (fun _ ↦ 1) hA t ω

/-- The centred count of the points in `(0, u ∧ t] × A` is a compensated integral of the indicator
of `(0, u] × A`. -/
example [SFinite ν] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hA : MeasurableSet A)
    (hνA : ν A ≠ ⊤) (u : ℝ≥0) :
    IsCompensatedPoissonIntegral ℱ P N ν (fun s y _ ↦ (Ioc 0 u).indicator 1 s * A.indicator 1 y)
      fun t ω ↦ (N ω).real (Ioc 0 (min u t) ×ˢ A) - (min u t : ℝ≥0) * ν.real A :=
  (hN.isPoissonRandomMeasure.isCompensatedPoissonIntegral_compensatedSum
    (indicator_mem_elementaryField hA hνA u)).congr
      (.of_forall fun ω t ↦ compensatedSum_indicator N hA u t ω)

/-- Its second moment at the time `t` is `(u ∧ t) ν(A)`. -/
example [SFinite ν] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hA : MeasurableSet A)
    (hνA : ν A ≠ ⊤) (u t : ℝ≥0) :
    ∫ ω, ((N ω).real (Ioc 0 (min u t) ×ˢ A) - (min u t : ℝ≥0) * ν.real A) ^ 2 ∂P =
      (min u t : ℝ≥0) * ν.real A := by
  have := hN.isProbabilityMeasure
  have hK := indicator_mem_elementaryField (Ω := Ω) (ℱ := ℱ) hA hνA u
  have h := hN.integral_compensatedSum_mul_compensatedSum hK hK t
  have hstep := elementaryField.integral_step_mul_step P ν 0 u 0 u t (fun _ ↦ 1) (fun _ ↦ 1) hA hA
  have hT : (timeMeasure t).real (Ioc 0 u) = (min u t : ℝ≥0) := by
    rw [measureReal_def, toReal_timeMeasure_Ioc_of_le t zero_le]
    simp
  simp only [mul_one, inter_self, hT, integral_const, probReal_univ, one_smul] at hstep
  rw [hstep] at h
  simpa only [compensatedSum_indicator N hA, ← pow_two] using h

end TauCeti.Examples.PoissonStochasticIntegral
