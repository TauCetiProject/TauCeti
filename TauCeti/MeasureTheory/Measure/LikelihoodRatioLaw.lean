/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Law of the real-valued likelihood ratio

For probability measures the law is a point mass at one for identical measures and at zero
for mutually singular measures. Its mean records the mass of the absolutely continuous part.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of `ω ↦ (Q.rnDeriv P ω).toReal` under the probability measure `P`.
Infinite derivative values map to zero. For finite `Q` the derivative is finite almost
everywhere under `P`, so this is the usual law of the likelihood ratio. -/
noncomputable def likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P] :
    ProbabilityMeasure ℝ :=
  ⟨P.map fun ω ↦ (Q.rnDeriv P ω).toReal,
    inferInstance⟩

/-- The law of the likelihood ratio, as a measure. -/
theorem coe_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P] :
    (P.likelihoodRatioLaw Q : Measure ℝ) = P.map fun ω ↦ (Q.rnDeriv P ω).toReal :=
  (rfl)

/-- If `Q` is singular to `P`, the likelihood ratio has law `δ₀`. -/
theorem MutuallySingular.coe_likelihoodRatioLaw {P Q : Measure Ω} [IsProbabilityMeasure P]
    (h : Q ⟂ₘ P) : (P.likelihoodRatioLaw Q : Measure ℝ) = dirac 0 := by
  rw [Measure.coe_likelihoodRatioLaw, map_congr (g := fun _ ↦ 0) (by
    filter_upwards [h.rnDeriv_ae_eq_zero] with ω hω
    simp [hω]), map_const, measure_univ, one_smul]

/-- The likelihood ratio of a probability measure with respect to itself has law `δ₁`. -/
@[simp]
theorem coe_likelihoodRatioLaw_self (P : Measure Ω) [IsProbabilityMeasure P] :
    (P.likelihoodRatioLaw P : Measure ℝ) = dirac 1 := by
  rw [coe_likelihoodRatioLaw, map_congr (g := fun _ ↦ 1) (by
    filter_upwards [rnDeriv_self P] with ω hω
    simp [hω]), map_const, measure_univ, one_smul]

/-- The mean of the likelihood ratio is the total mass of the part of `Q` that is absolutely
continuous with respect to `P`. -/
theorem integral_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] :
    ∫ v, v ∂(P.likelihoodRatioLaw Q : Measure ℝ) =
      Q.real univ - (Q.singularPart P).real univ := by
  rw [coe_likelihoodRatioLaw, integral_map
    (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable (by fun_prop), integral_toReal_rnDeriv']

end MeasureTheory.Measure
