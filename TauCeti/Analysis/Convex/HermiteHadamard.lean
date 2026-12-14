/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Integral
import TauCeti.Order.Interval.Set.Disjoint

/-!
# The Hermite–Hadamard inequality

For `a < b` and a function `φ` convex on `[a, b]`, the mean value of `φ` over `[a, b]` lies
between its value at the midpoint and the mean of its values at the endpoints:

`φ ((a + b) / 2) ≤ (b - a)⁻¹ ∫_a^b φ ≤ (φ a + φ b) / 2`.

A convex function on `[a, b]` need not be continuous at the endpoints, but it is integrable on
`[a, b]` (`ConvexOn.integrableOn_Icc`), so integrability is not a hypothesis.

## Main results

* `TauCeti.hermite_hadamard`: the Hermite–Hadamard inequality.
* `ConvexOn.sub_mul_le_intervalIntegral_midpoint`: the lower bound without normalization.
* `ConvexOn.intervalIntegral_le_sub_mul_add_div_two`: the upper (trapezoid) bound without
  normalization.
* `ConvexOn.sum_mul_le_intervalIntegral_midpoint`: the lower bound summed over separated
  centered intervals.

## Implementation notes

For `x ∈ [a, b]` the reflection `a + b - x` lies in `[a, b]`, and
`2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b` by `ConvexOn.two_mul_map_add_div_two_le` and
`ConvexOn.map_add_map_add_sub_le`. Integrating over `[a, b]`, where the reflection
preserves the integral, gives both inequalities.

## References

* P. S. Bullen, *A Dictionary of Inequalities*, Chapter I, Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open Set MeasureTheory

variable {a b : ℝ} {φ : ℝ → ℝ}

namespace TauCeti

/-- **The Hermite–Hadamard inequality**: for `a < b` and `φ` convex on `[a, b]`, the mean value
of `φ` over `[a, b]` lies between `φ ((a + b) / 2)` and `(φ a + φ b) / 2`. -/
theorem hermite_hadamard (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ (φ a + φ b) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hi : IntervalIntegrable φ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hφ.integrableOn_Icc
  have hi' : IntervalIntegrable (fun x ↦ φ (a + b - x)) volume a b := by
    simpa using (hi.comp_sub_left (a + b)).symm
  -- Reflecting `x ↦ a + b - x` preserves the integral, so the integral of
  -- `φ x + φ (a + b - x)` is twice that of `φ`.
  have h₂ : ∫ x in a..b, (φ x + φ (a + b - x)) = 2 * ∫ x in a..b, φ x := by
    rw [intervalIntegral.integral_add hi hi', intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left]
    ring
  have hlow := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hi')
    fun x hx ↦ hφ.two_mul_map_add_div_two_le hx
  have hup := intervalIntegral.integral_mono_on hab.le (hi.add hi') intervalIntegrable_const
    fun x hx ↦ hφ.map_add_map_add_sub_le hx
  rw [h₂, intervalIntegral.integral_const, smul_eq_mul] at hlow hup
  constructor
  · rw [le_inv_mul_iff₀ hba]
    nlinarith
  · rw [inv_mul_le_iff₀ hba]
    nlinarith

end TauCeti

/-- The integral of a convex function on an ordered interval is at least the width times
its value at the midpoint. This is the lower Hermite–Hadamard bound without normalization. -/
theorem ConvexOn.sub_mul_le_intervalIntegral_midpoint (hφ : ConvexOn ℝ (Icc a b) φ)
    (hab : a ≤ b) : (b - a) * φ ((a + b) / 2) ≤ ∫ x in a..b, φ x := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (le_inv_mul_iff₀ (sub_pos.mpr hlt)).mp (TauCeti.hermite_hadamard hlt hφ).1
  · simp

/-- The integral of a convex function on an ordered interval is at most the width times the
average of its endpoint values. This is the upper Hermite–Hadamard (trapezoid) bound without
normalization. -/
theorem ConvexOn.intervalIntegral_le_sub_mul_add_div_two (hφ : ConvexOn ℝ (Icc a b) φ)
    (hab : a ≤ b) : ∫ x in a..b, φ x ≤ (b - a) * ((φ a + φ b) / 2) := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (inv_mul_le_iff₀ (sub_pos.mpr hlt)).mp (TauCeti.hermite_hadamard hlt hφ).2
  · simp

/-- The weighted sum of midpoint values of a nonnegative convex function over separated centered
intervals is bounded by the integral over the enclosing interval `[a, b]`. Each width `r j`
is at most the distance to every other center. Negative widths are allowed, provided the
function is nonnegative also at their centers, which may lie outside `[a, b]`. -/
theorem ConvexOn.sum_mul_le_intervalIntegral_midpoint {ι : Type*} {s : Finset ι}
    {z r : ι → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) (hab : a ≤ b)
    (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t) (hneg : ∀ j ∈ s, r j < 0 → 0 ≤ φ (z j))
    (hends : ∀ j ∈ s, a ≤ z j - r j / 2 ∧ z j + r j / 2 ≤ b)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → r j ≤ |z j - z k|) :
    ∑ j ∈ s, r j * φ (z j) ≤ ∫ t in a..b, φ t := by
  let l j := z j - r j / 2
  let u j := z j + r j / 2
  have hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioc (l j) (u j)) := by
    intro j hj k hk hjk
    have hjk' := hsep j hj k hk hjk
    have hkj' := hsep k hk j hj hjk.symm
    rw [abs_sub_comm] at hkj'
    exact Ioc_disjoint_Ioc_of_add_le_abs_sub (r := r j / 2) (s := r k / 2) (by linarith)
  have hint : IntegrableOn φ (Ioc a b) := hφ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsubIoc (j) (hj : j ∈ s) : Ioc (l j) (u j) ⊆ Ioc a b :=
    Ioc_subset_Ioc (hends j hj).1 (hends j hj).2
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∑ j ∈ s, ∫ t in Ioc (l j) (u j), φ t := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hw : u j - l j = r j := by dsimp only [u, l]; ring
      rcases le_or_gt (l j) (u j) with hlu | hlu
      · have hsub : Icc (l j) (u j) ⊆ Icc a b :=
          Icc_subset_Icc (hends j hj).1 (hends j hj).2
        have hz : (l j + u j) / 2 = z j := by dsimp only [u, l]; ring
        simpa only [hw, hz, intervalIntegral.integral_of_le hlu] using
          (hφ.subset hsub (convex_Icc _ _)).sub_mul_le_intervalIntegral_midpoint hlu
      · rw [Ioc_eq_empty (not_lt_of_gt hlu), setIntegral_empty]
        have hr : r j < 0 := hw ▸ sub_neg.mpr hlu
        exact mul_nonpos_of_nonpos_of_nonneg hr.le (hneg j hj hr)
    _ = ∫ t in ⋃ j ∈ s, Ioc (l j) (u j), φ t :=
      (integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hdisj fun j hj ↦
        hint.mono_set (hsubIoc j hj)).symm
    _ ≤ _ := setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hφ₀ t (Ioc_subset_Icc_self ht))
      (.of_forall fun _ ht ↦ iUnion₂_subset hsubIoc ht)
