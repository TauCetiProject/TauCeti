/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.CompleteLattice

/-!
# Positivity of scalar multiples of measures

If `a μ ≤ b μ` for a nonzero measure `μ` and a positive scalar `a`, then `b` is positive.

## Main results

* `MeasureTheory.Measure.smul_restrict_le_of_subset`: a scalar multiple of a restricted measure
  stays below the same upper bound when the restriction set shrinks.
* `MeasureTheory.Measure.measure_inter_eq_zero_of_smul_restrict_le`: if a positive multiple of
  `μ.restrict s` is at most `ν`, then `μ` gives measure zero to the part in `s` of a `ν`-null set.
* `MeasureTheory.Measure.pos_of_smul_le_smul`: if `a μ ≤ b μ` for a nonzero measure `μ`, with
  `a > 0`, then `b > 0`.
-/

public section

open Set
open scoped ENNReal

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

end Measure

end MeasureTheory
