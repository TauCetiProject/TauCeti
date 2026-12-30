/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Convexity of sets of measures, as sets of signed measures

Measures form a module over `ℝ≥0∞`, and `MeasureTheory.Measure.toSignedMeasure` embeds the finite
measures into the real vector space of signed measures. This file compares the two notions of
convexity: a set of probability measures is convex over `ℝ≥0∞` as a set of measures exactly when it
is convex over `ℝ` as a set of signed measures, and it has the same extreme points in both senses.

## Main results

* `MeasureTheory.Measure.toSignedMeasure_mem_openSegment_iff`: open segments between finite
  measures agree in both modules.
* `MeasureTheory.ProbabilityMeasure.convex_image_toSignedMeasure_iff`: convexity of a set of
  probability measures agrees in both modules.
* `MeasureTheory.ProbabilityMeasure.extremePoints_image_toSignedMeasure`: so do extreme points.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

namespace Measure

variable {μ ν ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

/-- A finite measure lies in the open segment between two finite measures over `ℝ≥0∞` if and only if
this holds over `ℝ` for the associated signed measures. -/
theorem toSignedMeasure_mem_openSegment_iff :
    ρ.toSignedMeasure ∈ openSegment ℝ μ.toSignedMeasure ν.toSignedMeasure ↔
      ρ ∈ openSegment ℝ≥0∞ μ ν := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    lift a to ℝ≥0 using ha.le
    lift b to ℝ≥0 using hb.le
    refine ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hab, ?_⟩
    simpa only [← NNReal.smul_def, ← toSignedMeasure_smul, ← toSignedMeasure_add,
      toSignedMeasure_eq_toSignedMeasure_iff, ENNReal.smul_def] using h
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have hab' : a + b ≠ ∞ := hab ▸ ENNReal.one_ne_top
    lift a to ℝ≥0 using (ENNReal.add_ne_top.1 hab').1
    lift b to ℝ≥0 using (ENNReal.add_ne_top.1 hab').2
    refine ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hab, ?_⟩
    simpa only [← NNReal.smul_def, ← toSignedMeasure_smul, ← toSignedMeasure_add,
      toSignedMeasure_eq_toSignedMeasure_iff, ENNReal.smul_def] using h

end Measure

namespace ProbabilityMeasure

variable {S : Set (ProbabilityMeasure X)}

/-- A set of probability measures is convex over `ℝ` as a set of signed measures if and only if it
is convex over `ℝ≥0∞` as a set of measures. -/
theorem convex_image_toSignedMeasure_iff :
    Convex ℝ ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) '' S) ↔
      Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' S) := by
  simp only [convex_iff_openSegment_subset, forall_mem_image]
  refine forall₂_congr fun μ _ ↦ forall₂_congr fun ν _ ↦ ⟨fun h ρ hρ ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · have : IsProbabilityMeasure ρ := by
      obtain ⟨a, b, -, -, hab, rfl⟩ := hρ
      exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab _ _
    obtain ⟨σ, hσ, h⟩ := h (Measure.toSignedMeasure_mem_openSegment_iff.2 hρ)
    exact ⟨σ, hσ, Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 h⟩
  · -- A real convex combination of `μ` and `ν` is again a finite measure `σ`.
    obtain ⟨σ, _, rfl⟩ : ∃ (σ : Measure X) (_ : IsFiniteMeasure σ), σ.toSignedMeasure = ρ := by
      obtain ⟨a, b, ha, hb, -, rfl⟩ := hρ
      lift a to ℝ≥0 using ha.le
      lift b to ℝ≥0 using hb.le
      exact ⟨a • (μ : Measure X) + b • (ν : Measure X), inferInstance, by simp [NNReal.smul_def]⟩
    obtain ⟨σ', hσ', rfl⟩ := h (Measure.toSignedMeasure_mem_openSegment_iff.1 hρ)
    exact mem_image_of_mem _ hσ'

/-- The extreme points over `ℝ` of a set of probability measures, seen as signed measures, are its
extreme points over `ℝ≥0∞` as a set of measures. -/
theorem extremePoints_image_toSignedMeasure :
    extremePoints ℝ ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) '' S) =
      (fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        {ν | (ν : Measure X) ∈ extremePoints ℝ≥0∞ ((↑) '' S)} := by
  ext s
  constructor
  · intro h
    obtain ⟨ν, hν, rfl⟩ := h.1
    refine ⟨ν, mem_extremePoints_iff_left.2 ⟨mem_image_of_mem _ hν, ?_⟩, rfl⟩
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ hseg
    exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 <|
      (mem_extremePoints_iff_left.1 h).2 _ (mem_image_of_mem _ hμ₁) _ (mem_image_of_mem _ hμ₂)
        (Measure.toSignedMeasure_mem_openSegment_iff.2 hseg)
  · rintro ⟨ν, h, rfl⟩
    obtain ⟨ν', hν', he⟩ := h.1
    obtain rfl := toMeasure_injective he
    refine mem_extremePoints_iff_left.2 ⟨mem_image_of_mem _ hν', ?_⟩
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ hseg
    exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.2 <|
      (mem_extremePoints_iff_left.1 h).2 _ (mem_image_of_mem _ hμ₁) _ (mem_image_of_mem _ hμ₂)
        (Measure.toSignedMeasure_mem_openSegment_iff.1 hseg)

end ProbabilityMeasure

end MeasureTheory
