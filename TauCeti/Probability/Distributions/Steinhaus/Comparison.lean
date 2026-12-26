/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Steinhaus.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Comparing independent phases and real signs

Each member of a family of independent phases has the uniform law on the unit circle.
Hence the extended Lᵖ norm of a finite phase sum is the random norm with that coefficient
law, on every probability space carrying the phases and at every exponent.

For a finite family in a complex normed space, the extended Lᵖ norms of its
independent phase sum and its real sign sum are therefore comparable with factor `π / 2`
in both directions, for `1 ≤ p ≤ ∞`. The sign sum is evaluated on the uniform
cube `ι → ℤˣ`; the phases may be realized on any probability space.

These estimates transfer moment bounds between the two systems without any
completeness assumption on the vector space. They evaluate the comparison of the two
coefficient laws (`MeasureTheory.Measure.lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure`
and `MeasureTheory.Measure.lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw`) on these
realizations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, comparison of Rademacher and Steinhaus sums.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti

variable {Ω ι X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ι → Ω → Circle}

/-- Each member of a family of independent phases has the uniform law on the complex unit
circle. -/
theorem IndependentPhases.hasLaw_phaseLaw (hr : IndependentPhases μ r) (i : ι) :
    HasLaw (fun ω ↦ (r i ω : ℂ)) phaseLaw μ := by
  have := hr.independent.isProbabilityMeasure
  have hm : Measurable fun ω ↦ (r i ω : ℂ) := Circle.measurable_coe.comp (hr.measurable i)
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, Measure.isUnitLaw_iff_eq_phaseLaw.1 <| Measure.isUnitLaw_iff.2 ⟨?_, ?_⟩⟩
  · rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact .of_forall fun ω ↦ Circle.norm_coe (r i ω)
  · intro a ha
    obtain ⟨c, rfl⟩ : ∃ c : Circle, (c : ℂ) = a := ⟨⟨a, mem_sphere_zero_iff_norm.2 ha⟩, rfl⟩
    have h := congrArg (Measure.map fun z : Circle ↦ (z : ℂ)) (hr.map_mul i c)
    rw [Measure.map_map Circle.measurable_coe ((hr.measurable i).const_mul c),
      Measure.map_map Circle.measurable_coe (hr.measurable i)] at h
    rw [Measure.map_map (measurable_const_mul _) hm]
    simpa only [Function.comp_def, Circle.coe_mul] using h

variable [Fintype ι]

/-- The extended Lᵖ norm of an independent phase sum is the random norm with uniform phase
coefficients, on every realization of the phases and at every exponent. -/
theorem IndependentPhases.eLpNorm_sum_smul_eq_lawNorm
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (hr : IndependentPhases μ r) (p : ℝ≥0∞) (x : ι → X) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ = phaseLaw.lawNorm p x :=
  (hr.independent.comp _ fun _ ↦ Circle.measurable_coe).eLpNorm_sum_smul_eq_lawNorm
    hr.hasLaw_phaseLaw p x

variable [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The extended Lᵖ norm of an independent phase sum is at most `π / 2` times
the corresponding real-sign norm, including the essential-supremum endpoint. -/
theorem IndependentPhases.eLpNorm_sum_smul_le_pi_div_two_mul_eLpNorm_sum_units_smul
    (hr : IndependentPhases μ r) (x : ι → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ ≤
      ENNReal.ofReal (π / 2) *
        eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) := by
  rw [hr.eLpNorm_sum_smul_eq_lawNorm, eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure]
  exact Measure.lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hp x

/-- The extended Lᵖ norm of a real-sign sum is at most `π / 2` times
the corresponding independent phase norm, including the essential-supremum endpoint. -/
theorem IndependentPhases.eLpNorm_sum_units_smul_le_pi_div_two_mul_eLpNorm_sum_smul
    (hr : IndependentPhases μ r) (x : ι → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  rw [hr.eLpNorm_sum_smul_eq_lawNorm, eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure]
  exact Measure.lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hp x

end TauCeti
