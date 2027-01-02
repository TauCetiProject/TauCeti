/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Scalar multiples of measures

Equalities and bounds between scalar multiples of measures: moving a scalar to the other side,
restricting to a smaller set, comparing measures on a finite space, and normalizing a finite measure
to a probability measure.

## Main results

* `MeasureTheory.Measure.smul_restrict_le_of_subset`: a scalar multiple of a restricted measure
  stays below the same upper bound when the restriction set shrinks.
* `MeasureTheory.Measure.measure_inter_eq_zero_of_smul_restrict_le`: if a positive multiple of
  `μ.restrict s` is at most `ν`, then `μ` gives measure zero to the part in `s` of a `ν`-null set.
* `MeasureTheory.Measure.pos_of_smul_le_smul`: if `a μ ≤ b μ` for a nonzero measure `μ`, with
  `a > 0`, then `b > 0`.
* `MeasureTheory.Measure.smul_le_iff_le_inv_smul`: `c μ ≤ ν` if and only if `μ ≤ c⁻¹ ν`, for a
  finite nonzero scalar `c`.
* `MeasureTheory.Measure.eq_smul_of_smul_eq_smul`: if `c μ = d ν` for a finite nonzero scalar `c`,
  then `μ = (c⁻¹ d) ν`.
* `MeasureTheory.Measure.ne_zero_and_ne_top_of_smul_eq`: if `c μ` has a positive finite value, then
  `c` is finite and nonzero.
* `MeasureTheory.Measure.absolutelyContinuous_of_smul_le`: if `c ν ≤ μ` with `c ≠ 0`, then `ν` is
  absolutely continuous with respect to `μ`.
* `MeasureTheory.Measure.absolutelyContinuous_smul_add_smul_left`,
  `MeasureTheory.Measure.absolutelyContinuous_smul_add_smul_right`: `μ` and `ν` are absolutely
  continuous with respect to a combination `a • μ + b • ν` in which they have a nonzero weight.
* `MeasureTheory.Measure.AbsolutelyContinuous.exists_le_smul`: on a finite space, a finite measure
  is at most a multiple of any measure with respect to which it is absolutely continuous.
* `MeasureTheory.Measure.exists_isProbabilityMeasure_eq_smul`: a nonzero finite measure and some
  probability measure are multiples of each other.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

namespace Measure

/-- A bound on a scalar multiple of a restricted measure still holds on any smaller set. -/
theorem smul_restrict_le_of_subset {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {s t : Set α} {a : ℝ≥0∞} (hst : s ⊆ t) (h : a • μ.restrict t ≤ ν) :
    a • μ.restrict s ≤ ν :=
  (smul_le_smul_left a (μ.restrict_mono_set hst)).trans h

/-- If a positive multiple of `μ.restrict s` is at most `ν`, then `μ (s ∩ t) = 0` for every set `t`
with `ν t = 0`. -/
theorem measure_inter_eq_zero_of_smul_restrict_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s t : Set α} {a : ℝ≥0∞} (ha : 0 < a) (h : a • μ.restrict s ≤ ν)
    (ht : ν t = 0) : μ (s ∩ t) = 0 := by
  rw [inter_comm]
  exact measure_inter_eq_zero_of_restrict
    (((absolutelyContinuous_smul ha.ne').trans (absolutelyContinuous_of_le h)) ht)

/-- If `a μ ≤ b μ` for a nonzero measure `μ`, with `a > 0`, then `b > 0`. -/
theorem pos_of_smul_le_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℝ≥0∞}
    (ha : 0 < a) (h : a • μ ≤ b • μ) (hμ : μ ≠ 0) : 0 < b := by
  refine pos_iff_ne_zero.2 fun h0 => hμ ?_
  rw [h0, zero_smul, Measure.nonpos_iff_eq_zero'] at h
  exact (Measure.ennreal_smul_eq_zero.mp h).resolve_left ha.ne'

/-- For a finite nonzero scalar `c`, the lower bound `c μ ≤ ν` is the upper bound `μ ≤ c⁻¹ ν`. -/
theorem smul_le_iff_le_inv_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) : c • μ ≤ ν ↔ μ ≤ c⁻¹ • ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] using smul_le_smul_left c⁻¹ h
  · simpa only [smul_smul, ENNReal.mul_inv_cancel hc0 hc, one_smul] using smul_le_smul_left c h

/-- A finite nonzero scalar `c` in an equality `c μ = d ν` moves to the other side. -/
theorem eq_smul_of_smul_eq_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c d : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (h : c • μ = d • ν) : μ = (c⁻¹ * d) • ν := by
  rw [← smul_smul, ← h, smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul]

/-- If the multiple `c μ` of a measure takes a value in `(0, ∞)`, then `c ∈ (0, ∞)`. -/
theorem ne_zero_and_ne_top_of_smul_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ℝ≥0∞}
    (h : c • μ = ν) {s : Set α} (hs0 : ν s ≠ 0) (hs : ν s ≠ ∞) : c ≠ 0 ∧ c ≠ ∞ := by
  rw [← h, _root_.smul_apply, smul_eq_mul] at hs0 hs
  refine ⟨left_ne_zero_of_mul hs0, fun hc ↦ hs ?_⟩
  rw [hc, ENNReal.top_mul (right_ne_zero_of_mul hs0)]

/-- If a nonzero multiple of `ν` is at most `μ`, then `ν` is absolutely continuous with respect to
`μ`. The bound `ν ≤ c • μ` is `MeasureTheory.Measure.absolutelyContinuous_of_le_smul`. -/
theorem absolutelyContinuous_of_smul_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ 0) (h : c • ν ≤ μ) : ν ≪ μ :=
  (absolutelyContinuous_smul hc).trans (absolutelyContinuous_of_le h)

/-- A measure is absolutely continuous with respect to a combination `a • μ + b • ν` in which it has
a nonzero weight `a : ℝ≥0`. -/
theorem absolutelyContinuous_smul_add_smul_left {α : Type*} [MeasurableSpace α] {a : ℝ≥0}
    (ha : a ≠ 0) (b : ℝ≥0) (μ ν : Measure α) : μ ≪ a • μ + b • ν := by
  rw [← coe_nnreal_smul a μ]
  exact (absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).add_right _

/-- A measure is absolutely continuous with respect to a combination `a • μ + b • ν` in which it has
a nonzero weight `b : ℝ≥0`. -/
theorem absolutelyContinuous_smul_add_smul_right {α : Type*} [MeasurableSpace α] (a : ℝ≥0)
    {b : ℝ≥0} (hb : b ≠ 0) (μ ν : Measure α) : ν ≪ a • μ + b • ν := by
  rw [add_comm]
  exact absolutelyContinuous_smul_add_smul_left hb a ν μ

/-- On a finite space, a finite measure is at most a positive multiple of any measure with respect
to which it is absolutely continuous. -/
theorem AbsolutelyContinuous.exists_le_smul {α : Type*} [MeasurableSpace α] [Finite α]
    {μ ν : Measure α} [IsFiniteMeasure μ] (h : μ ≪ ν) : ∃ c : ℝ≥0, c ≠ 0 ∧ μ ≤ c • ν := by
  -- `c` is one more than the largest of the finitely many ratios `μ s / ν s`.
  obtain ⟨s₀, hs₀⟩ := Finite.exists_max fun s : Set α ↦ μ s / ν s
  have htop : μ s₀ / ν s₀ ≠ ∞ := by
    rcases eq_or_ne (ν s₀) 0 with h0 | h0
    · simp [h h0]
    · exact ENNReal.div_ne_top (measure_ne_top μ s₀) h0
  refine ⟨(μ s₀ / ν s₀).toNNReal + 1, by positivity, Measure.le_iff.2 fun s _ ↦ ?_⟩
  rw [coe_nnreal_smul_apply,
    ← ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top) (.inr (by simp)), ENNReal.coe_add,
    ENNReal.coe_toNNReal htop]
  exact (hs₀ s).trans le_self_add

/-- A nonzero finite measure and some probability measure are multiples of each other. This reduces
statements that scale with the measure from finite measures to probability measures. -/
theorem exists_isProbabilityMeasure_eq_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ] :
    ∃ (c : ℝ≥0) (ν : Measure α), IsProbabilityMeasure ν ∧ μ = c • ν ∧ ν = c⁻¹ • μ := by
  have hc : (μ univ).toNNReal ≠ 0 :=
    ENNReal.toNNReal_ne_zero.2 ⟨NeZero.ne _, measure_ne_top μ _⟩
  have hν : (μ univ)⁻¹ • μ = (μ univ).toNNReal⁻¹ • μ := by
    rw [ENNReal.smul_def, ENNReal.coe_inv hc, ENNReal.coe_toNNReal (measure_ne_top μ _)]
  exact ⟨_, _, inferInstance, by rw [hν, smul_inv_smul₀ hc], hν⟩

end Measure

end MeasureTheory
