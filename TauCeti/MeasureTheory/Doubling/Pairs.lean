/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Simultaneous visits under a relation

A lower bound on the volume of each forward fiber and an upper bound
on the volume of each reverse fiber give a pair outside two exceptional
sets. No measurable choice of a point in a fiber is needed.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {H : Type*} [MeasurableSpace H] {m : Measure H} [SFinite m]

private theorem fiber_bound {E : Set (H × H)} (he : MeasurableSet E) {A B : Set H}
    (ha : MeasurableSet A) (hb : MeasurableSet B) {a b : ℝ≥0∞}
    (hl : ∀ u ∈ A, a ≤ m (Prod.mk u ⁻¹' E))
    (hu : ∀ v, m ((fun u ↦ (u, v)) ⁻¹' E) ≤ b)
    (hs : ∀ u ∈ A, ∀ v, (u, v) ∈ E → v ∈ B) : a * m A ≤ b * m B := by
  let T := E ∩ Prod.fst ⁻¹' A
  have ht : MeasurableSet T := he.inter (ha.preimage measurable_fst)
  calc
    a * m A ≤ (m.prod m) T := by
      rw [Measure.prod_apply ht, ← lintegral_indicator_const ha a]
      apply lintegral_mono
      intro u
      by_cases h : u ∈ A
      · rw [indicator_of_mem h]
        exact (hl u h).trans (measure_mono (fun _ h' ↦ ⟨h', h⟩))
      · rw [indicator_of_notMem h]
        exact zero_le
    _ ≤ b * m B := by
      rw [Measure.prod_apply_symm ht, ← lintegral_indicator_const hb b]
      apply lintegral_mono
      intro v
      by_cases h : v ∈ B
      · rw [indicator_of_mem h]
        apply le_trans _ (hu v)
        exact measure_mono fun _ h' ↦ h'.1
      · rw [indicator_of_notMem h]
        have hz : (fun u ↦ (u, v)) ⁻¹' T = ∅ := eq_empty_of_forall_notMem
          fun u hu ↦ h (hs u hu.2 v hu.1)
        simp [hz]

/-- If the exceptional sets are small enough relative to the fiber
bounds and the volume of `S`, some pair avoids both. -/
theorem exists_pair_of_fiber_bounds {E : Set (H × H)} (he : MeasurableSet E)
    {S A B : Set H} (hs : MeasurableSet S)
    {a b : ℝ≥0∞} (hl : ∀ u ∈ S, a ≤ m (Prod.mk u ⁻¹' E))
    (hu : ∀ v, m ((fun u ↦ (u, v)) ⁻¹' E) ≤ b)
    (hsmall : a * m A + b * m B < a * m S) :
    ∃ u ∈ S, ∃ v, (u, v) ∈ E ∧ u ∉ A ∧ v ∉ B := by
  by_contra! h
  let A' := toMeasurable m A
  let B' := toMeasurable m B
  have hr := fiber_bound he (hs.diff (measurableSet_toMeasurable m A))
    (measurableSet_toMeasurable m B) (fun u hu ↦ hl u hu.1) hu
    fun u hu v he ↦ subset_toMeasurable m B
      (h u hu.1 v he fun ha ↦ hu.2 (subset_toMeasurable m A ha))
  apply hsmall.not_ge
  calc
    a * m S ≤ a * (m (S ∩ A') + m (S \ A')) :=
      mul_le_mul_right (measure_le_inter_add_sdiff m S A') _
    _ ≤ a * m A' + b * m B' := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_right (measure_mono inter_subset_right) _) hr
    _ = _ := by simp [A', B']

/-- A single relative tolerance works when the comparison of volumes
and both fiber bounds are uniform. -/
theorem exists_pair_tolerance {a b L : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) (hb : b ≠ ∞)
    (hL : L ≠ ∞) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ {s t x y : ℝ≥0∞}, s ≠ 0 → s ≠ ∞ → t ≤ L * s →
      x ≤ r * t → y ≤ r * t → a * x + b * y < a * s := by
  obtain ⟨r, hr, hm⟩ := ENNReal.exists_pos_mul_lt
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ha', hb⟩) hL) ha
  refine ⟨r, hr, fun {s t x y} hs hs' hle hx hy ↦ ?_⟩
  calc
    a * x + b * y ≤ a * (r * t) + b * (r * t) := by gcongr
    _ = (a + b) * (r * t) := (add_mul _ _ _).symm
    _ ≤ (a + b) * (r * (L * s)) := by gcongr
    _ = r * ((a + b) * L) * s := by ac_rfl
    _ < a * s := ENNReal.mul_lt_mul_left hs hs' hm

end MeasureTheory
