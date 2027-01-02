/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finiteness of right-invariant measures on compact groups

A compact group is covered by finitely many translates of a nonempty open set, so a right-invariant
measure on it is finite as soon as some nonempty open set has finite measure. For an infinite
right-invariant measure no continuous function other than zero is integrable, and the Bochner
integral of every continuous function is zero. So identities between integrals of continuous
functions on a compact group need no finiteness assumption on the measure.

## Main results

* `MeasureTheory.Measure.isFiniteMeasure_of_isMulRightInvariant_of_isOpen`: a right-invariant
  measure on a compact group which is finite on a nonempty open set is finite.
* `Continuous.integral_eq_zero_of_isMulRightInvariant_of_not_isFiniteMeasure`: the integral of a
  continuous function against an infinite right-invariant measure on a compact group is zero.
-/

public section

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]
  [MeasurableSpace G] {μ : Measure G} [μ.IsMulRightInvariant]

/-- A right-invariant measure on a compact group is finite if some nonempty open set has finite
measure. Only the continuity of translations is used, and the `σ`-algebra is arbitrary. -/
@[to_additive /-- A right-invariant measure on a compact additive group is finite if some nonempty
open set has finite measure. Only the continuity of translations is used, and the `σ`-algebra is
arbitrary. -/]
theorem MeasureTheory.Measure.isFiniteMeasure_of_isMulRightInvariant_of_isOpen {U : Set G}
    (hU : IsOpen U) (hne : U.Nonempty) (hμ : μ U ≠ ⊤) : IsFiniteMeasure μ := by
  by_cases hm : ∀ g : G, AEMeasurable (· * g) μ
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ (· * g) ⁻¹' U)
      (fun g ↦ hU.preimage (continuous_mul_const g))
      (fun x _ ↦ Set.mem_iUnion.2 ⟨x⁻¹ * u, by simpa using hu⟩)
    refine ⟨(measure_mono ht).trans_lt (measure_biUnion_lt_top t.finite_toSet fun g _ ↦ ?_)⟩
    calc μ ((· * g) ⁻¹' U) ≤ μ.map (· * g) U := Measure.le_map_apply (hm g) U
      _ = μ U := by rw [map_mul_right_eq_self]
      _ < ⊤ := hμ.lt_top
  · -- The pushforward along a map which is not a.e. measurable is a Dirac measure or zero.
    push Not at hm
    obtain ⟨g, hg⟩ := hm
    by_cases h0 : μ = 0
    · rw [h0]
      infer_instance
    · rw [← map_mul_right_eq_self μ g, Measure.map_of_not_aemeasurable_of_ne_zero hg h0]
      infer_instance

/-- For an infinite right-invariant measure on a compact group, the Bochner integral of every
continuous function is zero. -/
@[to_additive /-- For an infinite right-invariant measure on a compact additive group, the Bochner
integral of every continuous function is zero. -/]
theorem Continuous.integral_eq_zero_of_isMulRightInvariant_of_not_isFiniteMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : G → F} (hu : Continuous u)
    (hμ : ¬IsFiniteMeasure μ) : ∫ g, u g ∂μ = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h0
    exact h (by simp [h0])
  have hx' : 0 < ‖u x‖ := norm_pos_iff.2 hx
  exact hμ (Measure.isFiniteMeasure_of_isMulRightInvariant_of_isOpen
    (isOpen_lt continuous_const hu.norm) ⟨x, half_lt_self hx'⟩
    ((Integrable.of_integral_ne_zero h).measure_norm_gt_lt_top (half_pos hx')).ne)
