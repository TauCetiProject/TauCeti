/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.BoolIndicator

/-!
# The measure on `Bool` with given masses

A measure on `Bool` is determined by its masses at `false` and `true`. This file defines the
measure `TauCeti.boolMeasure a b` with mass `a` at `false` and `b` at `true`, for `a` and `b` in
`ℝ≥0∞`. Such measures are the priors of a test between two hypotheses; they need not have mass
`1`. They are also the laws of the indicators of events.

## Main definitions

* `TauCeti.boolMeasure a b`: the measure on `Bool` with mass `a` at `false` and `b` at `true`.

## Main statements

* `MeasureTheory.Measure.ext_bool`: measures on `Bool` with the same masses at `false` and `true`
  are equal.
* `MeasureTheory.Measure.boolMeasure_measure_singleton`: every measure on `Bool` is a `boolMeasure`.
* `MeasureTheory.Measure.map_not_apply_singleton`: the negation exchanges the masses at `false` and
  `true`.
* `MeasureTheory.Measure.map_boolIndicator_eq_boolMeasure`: the law under `μ` of the Boolean
  indicator of a null-measurable set `s` is `boolMeasure (μ sᶜ) (μ s)`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Lorenzo Luccioli:
file `Statlib/ForMathlib/MeasureTheory/Measure/Bool.lean` by Lorenzo Luccioli; that file is
adapted from testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) by
Rémy Degenne and Lorenzo Luccioli.
-/

public section

open MeasureTheory Set

open scoped ENNReal

/-- Two measures on `Bool` with the same masses at `false` and at `true` are equal. -/
@[ext]
theorem MeasureTheory.Measure.ext_bool {π₁ π₂ : Measure Bool}
    (h_false : π₁ {false} = π₂ {false}) (h_true : π₁ {true} = π₂ {true}) : π₁ = π₂ :=
  Measure.ext_iff_singleton.mpr (Bool.forall_bool.mpr ⟨h_false, h_true⟩)

namespace TauCeti

/-- The measure on `Bool` with mass `a` at `false` and `b` at `true`. -/
noncomputable def boolMeasure (a b : ℝ≥0∞) : Measure Bool :=
  a • Measure.dirac false + b • Measure.dirac true

theorem boolMeasure_def (a b : ℝ≥0∞) :
    boolMeasure a b = a • Measure.dirac false + b • Measure.dirac true := (rfl)

@[simp]
theorem boolMeasure_apply_false (a b : ℝ≥0∞) : boolMeasure a b {false} = a := by
  simp [boolMeasure]

@[simp]
theorem boolMeasure_apply_true (a b : ℝ≥0∞) : boolMeasure a b {true} = b := by
  simp [boolMeasure]

/-- The total mass of `boolMeasure a b`. The set is written `{false, true}`, which is the simp
normal form of `Set.univ : Set Bool` (`Bool.univ_eq`). -/
@[simp]
theorem boolMeasure_apply_pair (a b : ℝ≥0∞) : boolMeasure a b {false, true} = a + b := by
  simp [boolMeasure]

/-- Every measure on `Bool` is the `boolMeasure` of its masses. -/
@[simp]
theorem _root_.MeasureTheory.Measure.boolMeasure_measure_singleton (π : Measure Bool) :
    boolMeasure (π {false}) (π {true}) = π := by
  ext <;> simp

/-- `boolMeasure a b` is finite if and only if both masses are. -/
theorem isFiniteMeasure_boolMeasure_iff {a b : ℝ≥0∞} :
    IsFiniteMeasure (boolMeasure a b) ↔ a ≠ ∞ ∧ b ≠ ∞ := by
  simp [isFiniteMeasure_iff, lt_top_iff_ne_top]

/-- `boolMeasure a b` is a probability measure if and only if `a + b = 1`. -/
theorem isProbabilityMeasure_boolMeasure_iff {a b : ℝ≥0∞} :
    IsProbabilityMeasure (boolMeasure a b) ↔ a + b = 1 := by
  simp [isProbabilityMeasure_iff]

instance isFiniteMeasure_boolMeasure_one_one : IsFiniteMeasure (boolMeasure 1 1) :=
  isFiniteMeasure_boolMeasure_iff.2 ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩

@[simp]
theorem boolMeasure_zero_zero : boolMeasure 0 0 = 0 := by simp [boolMeasure]

@[simp]
theorem lintegral_boolMeasure (a b : ℝ≥0∞) (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂(boolMeasure a b) = a * f false + b * f true := by
  simp [boolMeasure]

@[simp]
theorem smul_boolMeasure (c a b : ℝ≥0∞) :
    c • boolMeasure a b = boolMeasure (c * a) (c * b) := by
  ext <;> simp

@[simp]
theorem withDensity_boolMeasure (a b : ℝ≥0∞) (f : Bool → ℝ≥0∞) :
    (boolMeasure a b).withDensity f = boolMeasure (a * f false) (b * f true) := by
  ext <;> simp

theorem restrict_boolMeasure_false (a b : ℝ≥0∞) :
    (boolMeasure a b).restrict {false} = boolMeasure a 0 := by
  ext <;> simp

theorem restrict_boolMeasure_true (a b : ℝ≥0∞) :
    (boolMeasure a b).restrict {true} = boolMeasure 0 b := by
  ext <;> simp

/-- The mass at `b` of the image of `π` by the negation is the mass of `π` at `!b`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_not_apply_singleton (π : Measure Bool) (b : Bool) :
    π.map not {b} = π {!b} := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b)]
  congr 1
  ext c
  simp [Bool.not_eq_eq_eq_not]

/-- The negation exchanges the two masses. -/
@[simp]
theorem map_not_boolMeasure (a b : ℝ≥0∞) : (boolMeasure a b).map not = boolMeasure b a := by
  ext <;> simp

/-- The law under `μ` of the Boolean indicator of a null-measurable set `s`. -/
theorem _root_.MeasureTheory.Measure.map_boolIndicator_eq_boolMeasure {X : Type*}
    [MeasurableSpace X] (μ : Measure X) {s : Set X} (hs : NullMeasurableSet s μ) :
    μ.map s.boolIndicator = boolMeasure (μ sᶜ) (μ s) := by
  have h : AEMeasurable s.boolIndicator μ :=
    ((measurableSet_toMeasurable μ s).measurable_boolIndicator.aemeasurable).congr <|
      hs.toMeasurable_ae_eq.mono fun x hx ↦ by
        classical exact if_congr hx rfl rfl
  ext <;> rw [Measure.map_apply₀ h (measurableSet_singleton _).nullMeasurableSet] <;>
    simp [preimage_boolIndicator_false, preimage_boolIndicator_true]

end TauCeti
