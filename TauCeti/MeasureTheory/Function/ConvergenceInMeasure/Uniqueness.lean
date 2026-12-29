/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Uniqueness of limits in measure along arbitrary filters

Mathlib's `MeasureTheory.tendstoInMeasure_ae_unique` says that a family has at most one limit in
measure, up to almost everywhere equality, along a countably generated filter. This file removes
the countability assumption. No measurability of the functions and no finiteness of the measure is
needed.

## Main results

* `MeasureTheory.TendstoInMeasure.ae_eq_of_neBot`: two limits in measure of the same family along a
  nontrivial filter are almost everywhere equal.
-/

public section

open Filter

namespace MeasureTheory

/-- Limits in measure along a nontrivial filter are almost everywhere unique. For a countably
generated filter this is Mathlib's `MeasureTheory.tendstoInMeasure_ae_unique`; here the filter is
arbitrary, for instance `atTop` on an uncountable directed set. -/
theorem TendstoInMeasure.ae_eq_of_neBot {α ι E : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [EMetricSpace E] {l : Filter ι} [NeBot l] {f : ι → α → E} {g h : α → E}
    (hg : TendstoInMeasure μ f l g) (hh : TendstoInMeasure μ f l h) : g =ᵐ[μ] h := by
  have hzero : ∀ᵐ x ∂μ, edist (g x) (h x) ≤ 0 := by
    refine (ae_le_const_iff_forall_gt_measure_zero _ _).2 fun ε hε ↦ ?_
    have hlim := (hg _ (ENNReal.half_pos hε.ne')).add (hh _ (ENNReal.half_pos hε.ne'))
    rw [add_zero] at hlim
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun i ↦
      (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    refine ((edist_triangle_left _ _ (f i x)).trans_lt ?_).not_ge hx
    simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hnot.1 hnot.2
  filter_upwards [hzero] with x hx using edist_eq_zero.1 (nonpos_iff_eq_zero.1 hx)

end MeasureTheory
