/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Basic
public import TauCeti.MeasureTheory.Group.Circle

/-!
# Normalized arc length on the unit circle

The measure `arcMeasure` is Tau Ceti's normalized arc length on `Circle`.  It is the constant
density instance of `circleDensityMeasure`, so it is a probability measure.  Its integer moments
are the orthogonality relations for the characters of the circle.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Polynomial ComplexConjugate Real
open scoped ENNReal

namespace TauCeti

local instance arcMeasureFactZeroLtTwoPi : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- Normalized arc length on the unit circle. -/
def arcMeasure : Measure Circle :=
  circleDensityMeasure fun _ ↦ 1

/-- The constant-density presentation of `arcMeasure`. -/
theorem arcMeasure_eq_normalizedCircleArcLength :
    arcMeasure = normalizedCircleArcLength := by
  exact circleDensityMeasure_one

/-- Normalized arc length is a probability measure. -/
instance isProbabilityMeasure_arcMeasure : IsProbabilityMeasure arcMeasure := by
  rw [arcMeasure_eq_normalizedCircleArcLength]
  infer_instance

private instance nullSingletonClass_normalizedCircleArcLength :
    NullSingletonClass normalizedCircleArcLength := by
  constructor
  intro z
  rw [normalizedCircleArcLength_def, smul_apply, smul_eq_mul, circleArcLength_def,
    Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable
      (measurableSet_singleton z)]
  simp only [Set.Subsingleton.measure_zero
    (Set.Subsingleton.preimage AddCircle.homeomorphCircle'.injective
      Set.subsingleton_singleton) (volume : Measure (AddCircle (2 * π))), mul_zero]

/-- Normalized arc length has no atoms. -/
instance nullSingletonClass_arcMeasure : NullSingletonClass arcMeasure where
  measure_singleton z := by
    rw [arcMeasure_eq_normalizedCircleArcLength]
    exact measure_singleton z

theorem arcMeasure_isNontrivial : IsNontrivial arcMeasure := by
  apply IsNontrivial.of_nullSingletonClass

/-- The integer moments of normalized arc length are the character orthogonality relations. -/
@[simp]
theorem integral_zpow_arcMeasure (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂arcMeasure = if k = 0 then 1 else 0 := by
  have h := integral_circleDensityMeasure (φ := fun _ ↦ (1 : ℝ))
    (g := fun w : ℂ ↦ w ^ k) (by fun_prop) (by intro z _; norm_num)
  rw [arcMeasure]
  calc
    _ = Real.circleAverage (fun ζ ↦ ζ ^ k) 0 1 := by simpa [one_smul] using h
    _ = _ := by simpa using (circleAverage_sub_zpow (c := 0) (R := 1) k)

@[simp]
theorem circleMoment_arcMeasure (k : ℤ) :
    Measure.circleMoment arcMeasure k = if k = 0 then 1 else 0 := by
  rw [Measure.circleMoment_def]
  exact integral_zpow_arcMeasure k

end TauCeti
