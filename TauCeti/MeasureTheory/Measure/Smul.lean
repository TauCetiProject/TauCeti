/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Scalar multiples of measures

Bounds between scalar multiples of measures: moving a scalar to the other side, restricting to a
smaller set, passing to the limit in the scalar, and comparing measures on a finite space.

## Main results

* `MeasureTheory.Measure.smul_restrict_le_of_subset`: a scalar multiple of a restricted measure
  stays below the same upper bound when the restriction set shrinks.
* `MeasureTheory.Measure.measure_inter_eq_zero_of_smul_restrict_le`: if a positive multiple of
  `μ.restrict s` is at most `ν`, then `μ` gives measure zero to the part in `s` of a `ν`-null set.
* `MeasureTheory.Measure.le_smul_of_forall_lt_le_smul`: domination by every larger scalar
  gives domination by the limiting positive scalar.
* `MeasureTheory.Measure.pos_of_smul_le_smul`: if `a μ ≤ b μ` for a nonzero measure `μ`, with
  `a > 0`, then `b > 0`.
* `MeasureTheory.Measure.smul_le_iff_le_inv_smul`: `c μ ≤ ν` if and only if `μ ≤ c⁻¹ ν`, for a
  finite nonzero scalar `c`.
* `MeasureTheory.Measure.absolutelyContinuous_of_smul_le`: if `c ν ≤ μ` with `c ≠ 0`, then `ν` is
  absolutely continuous with respect to `μ`.
* `MeasureTheory.Measure.absolutelyContinuous_smul_add_smul_left`,
  `MeasureTheory.Measure.absolutelyContinuous_smul_add_smul_right`: `μ` and `ν` are absolutely
  continuous with respect to a combination `a • μ + b • ν` in which they have a nonzero weight.
* `MeasureTheory.Measure.AbsolutelyContinuous.exists_le_smul`: on a finite space, a finite measure
  is at most a multiple of any measure with respect to which it is absolutely continuous.

The limiting scalar bound is used to extend the open-set mass estimates in Riccardo Brasca's
`VariableComassMeasureConvergence.lean` to arbitrary sets. The open-set estimates are in
ColdingMinicozziTheory at commit `ba6f65bfe13f`.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/ba6f65bfe13f
-/

public section

open Filter Set
open scoped Topology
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

/-- Domination by every larger positive scalar implies domination by the scalar itself. -/
theorem le_smul_of_forall_lt_le_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ℝ≥0} (hc : 0 < c) (h : ∀ d > c, μ ≤ d • ν) : μ ≤ c • ν := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hlim : Tendsto (fun d : ℝ≥0 ↦ (d : ℝ≥0∞) * ν A) (𝓝[>] c) (𝓝 ((c : ℝ≥0∞) * ν A)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| (ENNReal.continuousAt_mul_const
      (Or.inr (by exact_mod_cast hc.ne'))).comp ENNReal.continuous_coe.continuousAt
  refine ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun d hd ↦ ?_
  have hle := Measure.le_iff.1 (h d hd) A hA
  rwa [smul_apply, ENNReal.smul_def, smul_eq_mul] at hle

/-- For a finite nonzero scalar `c`, the lower bound `c μ ≤ ν` is the upper bound `μ ≤ c⁻¹ ν`. -/
theorem smul_le_iff_le_inv_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) : c • μ ≤ ν ↔ μ ≤ c⁻¹ • ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] using smul_le_smul_left c⁻¹ h
  · simpa only [smul_smul, ENNReal.mul_inv_cancel hc0 hc, one_smul] using smul_le_smul_left c h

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

end Measure

end MeasureTheory
