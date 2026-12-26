/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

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
open scoped ENNReal Topology

namespace MeasureTheory

/-- Limits in measure along a nontrivial filter are almost everywhere unique. For a countably
generated filter this is Mathlib's `MeasureTheory.tendstoInMeasure_ae_unique`; here the filter is
arbitrary, for instance `atTop` on an uncountable directed set. -/
theorem TendstoInMeasure.ae_eq_of_neBot {α ι E : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [EMetricSpace E] {l : Filter ι} [NeBot l] {f : ι → α → E} {g h : α → E}
    (hg : TendstoInMeasure μ f l g) (hh : TendstoInMeasure μ f l h) : g =ᵐ[μ] h := by
  have hzero (n : ℕ) : ∀ᵐ x ∂μ, edist (g x) (h x) < (n : ℝ≥0∞)⁻¹ := by
    have hε : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ / 2 := by simp
    have hlim := (hg _ hε).add (hh _ hε)
    rw [add_zero] at hlim
    refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun i ↦
      (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    refine hx ((edist_triangle_left _ _ (f i x)).trans_lt ?_)
    simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hnot.1 hnot.2
  filter_upwards [ae_all_iff.2 hzero] with x hx
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (edist_pos.2 hne).ne'
  exact (hx n).not_gt hn

end MeasureTheory
