/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Scalar multiples of measures

Bounds between scalar multiples of measures: moving a scalar to the other side, restricting to a
smaller set, and comparing measures on a finite space.

## Main results

* `MeasureTheory.Measure.smul_restrict_le_of_subset`: a scalar multiple of a restricted measure
  stays below the same upper bound when the restriction set shrinks.
* `MeasureTheory.Measure.pos_of_smul_le_smul`: if `a μ ≤ b μ` for a nonzero measure `μ`, with
  `a > 0`, then `b > 0`.
* `MeasureTheory.Measure.smul_le_iff_le_inv_smul`: `c μ ≤ ν` if and only if `μ ≤ c⁻¹ ν`, for a
  finite nonzero scalar `c`.
* `MeasureTheory.Measure.ofReal_smul`: the multiples of a measure by `ENNReal.ofReal r` and by
  `r.toNNReal` agree.
* `MeasureTheory.Measure.exists_le_smul_of_forall_singleton_ne_zero`: on a finite space, a finite
  measure is at most a multiple of any measure charging every point.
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

/-- The multiple of a measure by the extended nonnegative real `ENNReal.ofReal r` is its multiple by
the nonnegative real `r.toNNReal`. -/
theorem ofReal_smul {α : Type*} [MeasurableSpace α] (r : ℝ) (μ : Measure α) :
    ENNReal.ofReal r • μ = r.toNNReal • μ := by
  rw [ENNReal.ofReal, coe_nnreal_smul]

/-- On a finite space, a finite measure is at most a positive multiple of any measure giving every
point positive mass. -/
theorem exists_le_smul_of_forall_singleton_ne_zero {α : Type*} [MeasurableSpace α] [Finite α]
    (μ : Measure α) [IsFiniteMeasure μ] {ν : Measure α} (hν : ∀ x, ν {x} ≠ 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ ≤ c • ν := by
  cases isEmpty_or_nonempty α
  · exact ⟨1, one_ne_zero, by rw [Measure.eq_zero_of_isEmpty μ]; exact Measure.zero_le _⟩
  -- With `ν {x₀}` the least mass of a point, `μ s ≤ μ univ ≤ c * ν {x₀} ≤ c * ν s` if `s ≠ ∅`.
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun x ↦ ν {x}
  have hdiv : μ univ / ν {x₀} ≠ ∞ := ENNReal.div_ne_top (measure_ne_top μ univ) (hν x₀)
  refine ⟨(μ univ / ν {x₀}).toNNReal + 1, by positivity, Measure.le_iff.2 fun s _ ↦ ?_⟩
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hle : μ univ / ν {x₀} ≤ ((μ univ / ν {x₀}).toNNReal + 1 : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hdiv]
    exact le_self_add
  calc μ s ≤ μ univ := measure_mono (subset_univ s)
    _ ≤ ((μ univ / ν {x₀}).toNNReal + 1 : ℝ≥0) * ν {x₀} :=
      (ENNReal.div_le_iff_le_mul (.inl (hν x₀)) (.inr (by simp))).1 hle
    _ ≤ ((μ univ / ν {x₀}).toNNReal + 1 : ℝ≥0) * ν s := by
      gcongr _ * ?_
      exact (hx₀ x).trans (measure_mono (singleton_subset_iff.2 hx))
    _ = (((μ univ / ν {x₀}).toNNReal + 1) • ν) s := (coe_nnreal_smul_apply _ ν s).symm

end Measure

end MeasureTheory
