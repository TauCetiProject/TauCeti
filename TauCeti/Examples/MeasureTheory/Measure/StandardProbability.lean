/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.MeasureTheory.Measure.StandardProbability

/-!
# Worked examples: standard probability spaces

These examples test `MeasureTheory.Measure.IsStandardProbability` and
`MeasureTheory.Measure.IsStandardNonatomicProbability` on small cases:

* Lebesgue measure on `unitInterval` is standard nonatomic, both with its Borel σ-algebra and in
  its completed form `volume.completion` on `NullMeasurableSpace unitInterval volume`;
* two points of mass `1/2`, the uniform law `ProbabilityTheory.uniformOn univ` on `Bool`, form a
  standard probability space that is not nonatomic, since each point is an atom;
* `(1/2) • volume.restrict (Icc 0 1) + (1/2) • dirac 2` on `ℝ`, written as the atom mixture
  `MeasureTheory.Measure.atomMixture (volume.restrict (Icc 0 1)) 2 unitInterval.half`, is
  standard and not nonatomic, since `{2}` is an atom.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set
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

/-- Two points of mass `1/2`, the uniform law on `Bool`, form a standard probability space. -/
theorem isStandardProbability_uniformOn_bool :
    (uniformOn (univ : Set Bool)).IsStandardProbability :=
  isStandardProbability_of_standardBorelSpace _

/-- Two points of mass `1/2` do not form a standard nonatomic probability space: each point is an
atom. -/
theorem not_isStandardNonatomicProbability_uniformOn_bool :
    ¬ (uniformOn (univ : Set Bool)).IsStandardNonatomicProbability := fun h ↦
  have := h.noAtoms
  NoAtoms.not_isAtom (μ := uniformOn (univ : Set Bool)) {true}
    (isAtom_singleton_iff.mpr (by rw [uniformOn_univ, count_singleton]; simp))

/-! ### An interval together with one atom -/

/-- The mixture of Lebesgue measure on `[0, 1]` with an atom at `2`, each of weight `1/2`, is
`(1/2) • volume.restrict (Icc 0 1) + (1/2) • dirac 2`. -/
theorem atomMixture_Icc_two_half :
    atomMixture (volume.restrict (Icc (0 : ℝ) 1)) 2 unitInterval.half =
      (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc 0 1) + (2⁻¹ : ℝ≥0∞) • dirac 2 := by
  rw [atomMixture_def, unitInterval.coe_half, add_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- Half of Lebesgue measure on `[0, 1]` together with an atom of mass `1/2` at `2` is a standard
probability. -/
theorem isStandardProbability_atomMixture_Icc_two_half :
    (atomMixture (volume.restrict (Icc (0 : ℝ) 1)) 2 unitInterval.half).IsStandardProbability :=
  isStandardProbability_of_standardBorelSpace _

/-- Half of Lebesgue measure on `[0, 1]` together with an atom of mass `1/2` at `2` is not a
standard nonatomic probability: the point `2` is an atom. -/
theorem not_isStandardNonatomicProbability_atomMixture_Icc_two_half :
    ¬ (atomMixture (volume.restrict (Icc (0 : ℝ) 1)) 2
      unitInterval.half).IsStandardNonatomicProbability := fun h ↦
  have := h.noAtoms
  NoAtoms.not_isAtom (μ := atomMixture (volume.restrict (Icc (0 : ℝ) 1)) 2 unitInterval.half) {2}
    (isAtom_singleton_iff.mpr (by simp [atomMixture_singleton, unitInterval.coe_half]))

end TauCeti.Examples.StandardProbability
