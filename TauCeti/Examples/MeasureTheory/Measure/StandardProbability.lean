/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.StandardProbability

/-!
# Worked examples: standard probability spaces

These examples test `MeasureTheory.Measure.IsStandardProbability` and
`MeasureTheory.Measure.IsStandardNonatomicProbability` on small cases:

* Lebesgue measure on `unitInterval` is standard nonatomic, both with its Borel σ-algebra and in
  its completed form `volume.completion` on `NullMeasurableSpace unitInterval volume`;
* two points of mass `1/2` form a standard probability space that is not nonatomic, since each
  point is an atom;
* `(1/2) • volume.restrict (Icc 0 1) + (1/2) • dirac 2` on `ℝ` is standard and not nonatomic,
  since `{2}` is an atom.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal unitInterval

namespace TauCeti.Examples.StandardProbability

/-! ### Lebesgue measure on the unit interval -/

/-- Lebesgue measure on the unit interval, with its Borel σ-algebra, is standard nonatomic. -/
example : (volume : Measure I).IsStandardNonatomicProbability :=
  isStandardNonatomicProbability_volume_unitInterval

/-- Lebesgue measure on the Lebesgue σ-algebra of the unit interval is standard nonatomic. -/
example : (volume : Measure I).completion.IsStandardNonatomicProbability :=
  isStandardNonatomicProbability_completion_iff.mpr
    isStandardNonatomicProbability_volume_unitInterval

/-- Lebesgue measure on the Lebesgue σ-algebra of the unit interval is standard. -/
example : (volume : Measure I).completion.IsStandardProbability :=
  isStandardProbability_completion_iff.mpr
    isStandardNonatomicProbability_volume_unitInterval.isStandardProbability

/-! ### Two points of mass `1/2` -/

/-- The fair measure on two points. -/
noncomputable def twoPoints : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (dirac false + dirac true)

theorem twoPoints_singleton (b : Bool) : twoPoints {b} = 2⁻¹ := by
  cases b <;> simp [twoPoints]

instance : IsProbabilityMeasure twoPoints :=
  ⟨by
    simp only [twoPoints, smul_apply, add_apply, measure_univ, smul_eq_mul, mul_add, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

/-- Two points of mass `1/2` form a standard probability space. -/
theorem isStandardProbability_twoPoints : twoPoints.IsStandardProbability :=
  isStandardProbability_of_standardBorelSpace twoPoints

/-- Two points of mass `1/2` do not form a standard nonatomic probability space: each point is an
atom. -/
theorem not_isStandardNonatomicProbability_twoPoints :
    ¬ twoPoints.IsStandardNonatomicProbability := fun h ↦
  have := h.noAtoms
  NoAtoms.not_isAtom (μ := twoPoints) {true}
    (isAtom_singleton_iff.mpr (by simp [twoPoints_singleton]))

/-! ### An interval together with one atom -/

/-- Half of Lebesgue measure on `[0, 1]` together with an atom of mass `1/2` at `2`. -/
noncomputable def intervalWithAtom : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc 0 1) + (2⁻¹ : ℝ≥0∞) • dirac 2

instance : IsProbabilityMeasure intervalWithAtom :=
  ⟨by
    simp only [intervalWithAtom, add_apply, smul_apply, restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, measure_univ, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

/-- Half of Lebesgue measure on `[0, 1]` together with an atom of mass `1/2` at `2` is a standard
probability. -/
theorem isStandardProbability_intervalWithAtom : intervalWithAtom.IsStandardProbability :=
  isStandardProbability_of_standardBorelSpace intervalWithAtom

/-- Half of Lebesgue measure on `[0, 1]` together with an atom of mass `1/2` at `2` is not a
standard nonatomic probability. -/
theorem not_isStandardNonatomicProbability_intervalWithAtom :
    ¬ intervalWithAtom.IsStandardNonatomicProbability := fun h ↦
  have := h.noAtoms
  NoAtoms.not_isAtom (μ := intervalWithAtom) {2}
    (isAtom_singleton_iff.mpr (by simp [intervalWithAtom]))

end TauCeti.Examples.StandardProbability
