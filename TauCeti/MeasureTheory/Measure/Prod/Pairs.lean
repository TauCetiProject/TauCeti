/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Prod

/-!
# Simultaneous visits under a relation

A lower bound on the volume of each forward fiber and an upper bound
on the volume of each reverse fiber give a pair outside two exceptional
sets when they are sufficiently small relative to the bounds and the
volume of the starting set. No measurable choice of a point is needed.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- If the exceptional sets are small enough relative to the fiber
bounds and the volume of `S`, some pair avoids both. -/
theorem exists_pair_of_fiber_bounds {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Set (α × β)} (he : MeasurableSet E) {S A : Set α} {B : Set β}
    {a b : ℝ≥0∞} (hl : ∀ u ∈ S, a ≤ ν (Prod.mk u ⁻¹' E))
    (hu : ∀ v, μ ((fun u ↦ (u, v)) ⁻¹' E) ≤ b)
    (hsmall : a * μ A + b * ν B < a * μ S) :
    ∃ u ∈ S, ∃ v, (u, v) ∈ E ∧ u ∉ A ∧ v ∉ B := by
  by_contra! h
  have hr : a * μ (S \ A) ≤ b * ν B :=
    mul_measure_le_of_fiber_bounds he (fun u hu ↦ hl u hu.1) hu
      fun u hu v he ↦ h u hu.1 v he hu.2
  apply hsmall.not_ge
  calc
    a * μ S ≤ a * (μ (S ∩ A) + μ (S \ A)) :=
      mul_le_mul_right (measure_le_inter_add_sdiff μ S A) _
    _ ≤ a * μ A + b * ν B := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_right (measure_mono inter_subset_right) _) hr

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
