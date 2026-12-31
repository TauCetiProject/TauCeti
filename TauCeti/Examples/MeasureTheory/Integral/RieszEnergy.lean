/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Integral.RieszPotential.Positivity

/-!
# The Riesz energy of a difference of two atoms

The Riesz energy of `μ₁ - μ₂` is nonnegative for measures of finite energy
(`TauCeti.rieszEnergyDiff_nonneg`), and this fails without the finite-energy hypotheses. For
`α < n`, two distinct unit masses both have infinite energy, and the energy of their difference
takes the value `-2 ‖a - b‖ ^ (α - n) < 0`.
-/

open MeasureTheory Module TauCeti
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

example {α : ℝ} (hα : α < finrank ℝ E) (a : E) :
    energy ((finrank ℝ E : ℝ) - α) (Measure.dirac a) = ∞ := by
  rw [energy_dirac _ (measurableSet_singleton a), ENNReal.zero_rpow_of_neg (by linarith)]

example {α : ℝ} (hα : α < finrank ℝ E) {a b : E} (hab : a ≠ b) :
    rieszEnergyDiff α (Measure.dirac a) (Measure.dirac b) = -2 * ‖a - b‖ ^ (α - finrank ℝ E) ∧
      rieszEnergyDiff α (Measure.dirac a) (Measure.dirac b) < 0 := by
  have h : rieszEnergyDiff α (Measure.dirac a) (Measure.dirac b) =
      -2 * ‖a - b‖ ^ (α - finrank ℝ E) := by
    simp [rieszEnergyDiff_def, rieszMutualEnergy_def, lintegral_dirac,
      ENNReal.zero_rpow_of_neg (sub_neg.2 hα), ← ENNReal.toReal_rpow]
  have hpos : 0 < ‖a - b‖ ^ (α - finrank ℝ E) :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hab)) _
  exact ⟨h, by rw [h]; linarith⟩
