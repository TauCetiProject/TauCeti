/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Worked examples: differential entropy of uniform laws and point masses

These examples check the sign and the normalization of `TauCeti.differentialEntropy` on laws whose
entropy is explicit (Polyanskiy–Wu, Definition 2.6).

* The uniform law on `[0, 2]` has differential entropy `log 2`; a definition without the minus
  sign in front of the Boltzmann entropy would give `-log 2`.
* On the line, a point mass and the two-point law `(δ₋₁ + δ₁) / 2` have differential entropy `⊥`:
  they have no density.
* In dimension `0` the space is a point, `volume` is the only probability measure, and its
  differential entropy is `0`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.DifferentialEntropyExamples

/-- The uniform law on `[0, 2]` has differential entropy `log 2`. -/
example : differentialEntropy (volume[|Icc (0 : ℝ) 2]) = Real.log 2 := by
  simp

/-- A point mass on the line has differential entropy `⊥`. -/
example (a : ℝ) : differentialEntropy (Measure.dirac a) = ⊥ := by
  simp

/-- The two-point law `(δ₋₁ + δ₁) / 2` on the line has differential entropy `⊥`. -/
example : differentialEntropy ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1)) = ⊥ :=
  differentialEntropy_eq_bot_of_countable (countable_singleton 1) (by simp)

/-- In dimension `0` every probability measure is `volume`, the point mass at the only point, and
has differential entropy `0`. -/
example {ι : Type*} [Fintype ι] [IsEmpty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] : differentialEntropy μ = 0 := by
  have hμ : μ = volume := by
    rw [volume_euclideanSpace_eq_dirac]
    exact Measure.eq_dirac_of_subsingleton μ _
  simp [hμ, differentialEntropy_eq_neg_boltzmannEntropy]

end TauCeti.DifferentialEntropyExamples
