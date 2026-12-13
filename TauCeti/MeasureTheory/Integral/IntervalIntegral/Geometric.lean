/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Integrating geometric scale sums

Integration over one multiplicative cell converts a finite geometric scale sum into an
integral over the corresponding consecutive cells. Consequently a uniform bound on all
finite scale sums bounds every truncated logarithmic integral, with the factor `log q`
for the dilation ratio `q > 1`. The cutoffs need not be powers of `q`: at each point of the
base cell, restricting to the cutoff interval selects a finite subset of scales.

This applies to continuous scale averages of convolution operators, where the finite
scale estimates come from unconditional dyadic decompositions.
-/

public noncomputable section

open MeasureTheory Set

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating a finite geometric sum over one multiplicative cell unfolds it to the
integral over all the consecutive cells, including negative integer scales. -/
theorem integral_sum_zpow_smul_comp_mul {q : ℝ} (hq : 0 < q) (f : ℝ → E)
    {m n : ℤ} (hmn : m ≤ n)
    (hf : ∀ j ∈ Finset.Ico m n, IntervalIntegrable f volume (q ^ j) (q ^ (j + 1))) :
    (∫ r in (1 : ℝ)..q, ∑ j ∈ Finset.Ico m n, q ^ j • f (q ^ j * r)) =
      ∫ t in q ^ m..q ^ n, f t := by
  have hi (j : ℤ) (hj : j ∈ Finset.Ico m n) :
      IntervalIntegrable (fun r ↦ q ^ j • f (q ^ j * r)) volume 1 q := by
    have h := (hf j hj).comp_mul_left (c := q ^ j) (by simp) (by simp)
    simpa only [div_self (ne_of_gt (zpow_pos hq j)),
      Pi.smul_def, zpow_add₀ hq.ne', zpow_one,
      mul_div_cancel_left₀ _ (ne_of_gt (zpow_pos hq j))] using h.smul (q ^ j)
  rw [_root_.intervalIntegral.integral_finsetSum hi]
  simp_rw [_root_.intervalIntegral.integral_smul,
    _root_.intervalIntegral.smul_integral_comp_mul_left, mul_one,
    ← zpow_add_one₀ hq.ne']
  exact sum_integral_adjacent_intervals_Ico_int hmn _ hf

/-- Uniform bounds for all finite geometric scale sums give the same bound, multiplied
by `log q`, for every logarithmic scale integral. The interval cutoffs are arbitrary
positive real numbers, rather than only geometric grid points. -/
theorem norm_integral_inv_smul_le_of_sum_zpow_le {q a b C : ℝ} (hq : 1 < q)
    (ha : 0 < a) (hab : a ≤ b) (f : ℝ → E)
    (hf : IntervalIntegrable (fun t ↦ t⁻¹ • f t) volume a b)
    (hC : ∀ (s : Finset ℤ) (r : ℝ), r ∈ Ico 1 q → ‖∑ j ∈ s, f (q ^ j * r)‖ ≤ C) :
    ‖∫ t in a..b, t⁻¹ • f t‖ ≤ Real.log q * C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow ha hq
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (ha.trans_le hab) hq
  have hmk : m ≤ k + 1 := by
    by_contra h
    have hp : q ^ (k + 1) ≤ q ^ m := (zpow_le_zpow_right₀ hq.le (by omega))
    exact (not_lt_of_ge (hp.trans (hm.1.trans hab))) hk.2
  let g : ℝ → E := (Ioc a b).indicator (fun t ↦ t⁻¹ • f t)
  have hg : Integrable g := (hf.1).integrable_indicator measurableSet_Ioc
  have heq : (∫ t in q ^ m..q ^ (k + 1), g t) = ∫ t in a..b, t⁻¹ • f t := by
    rw [_root_.intervalIntegral.integral_of_le (zpow_le_zpow_right₀ hq.le hmk),
      _root_.intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hm.1 hk.2.le)]
  rw [← heq, ← integral_sum_zpow_smul_comp_mul hq0 g hmk
    (fun _ _ ↦ hg.intervalIntegrable)]
  have hi : IntervalIntegrable (fun r : ℝ ↦ r⁻¹ * C) volume 1 q := by
    apply IntervalIntegrable.mul_const
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro r hr
    rw [uIcc_of_le hq.le] at hr
    exact ne_of_gt (zero_lt_one.trans_le hr.1)
  refine (_root_.intervalIntegral.norm_integral_le_of_norm_le hq.le ?_ hi).trans_eq ?_
  · filter_upwards [Measure.ae_ne volume q] with r hrq hr
    let s := (Finset.Ico m (k + 1)).filter (fun j ↦ q ^ j * r ∈ Ioc a b)
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hsum : (∑ j ∈ Finset.Ico m (k + 1), q ^ j • g (q ^ j * r)) =
        r⁻¹ • ∑ j ∈ s, f (q ^ j * r) := by
      rw [Finset.smul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : q ^ j * r ∈ Ioc a b
      · simp only [g, indicator_of_mem hj, ite_eq_left hj, smul_smul]
        congr 1
        field_simp
      · simp [g, hj]
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact mul_le_mul_of_nonneg_left (hC s r ⟨hr.1.le, lt_of_le_of_ne hr.2 hrq⟩)
      (inv_nonneg.mpr hr0.le)
  · rw [_root_.intervalIntegral.integral_mul_const,
      _root_.integral_inv_of_pos zero_lt_one hq0, div_one]

end TauCeti.intervalIntegral
