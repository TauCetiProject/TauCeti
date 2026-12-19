/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted medians of finite real families

The minimizers of a nonnegatively weighted sum of absolute deviations are exactly the points
with at most half the total weight on either open half-line.
-/

public section

open Finset Set

namespace TauCeti

private theorem exists_right_step {ι : Type*} [Finite ι] (a : ι → ℝ) (z : ℝ) :
    ∃ t, z < t ∧ ∀ i, z < a i → t ≤ a i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨z + 1, by linarith, fun i ↦ isEmptyElim i⟩
  | inr hn =>
    let b i := if z < a i then a i else z + 1
    obtain ⟨j, hj⟩ := Finite.exists_min b
    refine ⟨b j, ?_, fun i hi ↦ (hj i).trans_eq (ite_eq_left hi)⟩
    dsimp [b]
    split <;> linarith

/-- A point minimizes the weighted absolute deviation on its right half-line exactly when
at most half the total weight lies strictly above it. -/
theorem isMinOn_Ici_sum_weighted_abs_iff {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : ℝ) :
    IsMinOn (fun y ↦ ∑ i, w i * |y - a i|) (Ici z) z ↔
      2 * (∑ i, if z < a i then w i else 0) ≤ ∑ i, w i := by
  rw [isMinOn_iff]
  simp only [mem_Ici]
  classical
  let d i := w i - 2 * (if z < a i then w i else 0)
  have ds : ∑ i, d i = (∑ i, w i) - 2 * ∑ i, if z < a i then w i else 0 := by
    simp [d, sum_sub_distrib, mul_sum]
  have bound (y : ℝ) (hy : z ≤ y) (i : ι) :
      d i * (y - z) ≤ w i * |y - a i| - w i * |z - a i| := by
    by_cases h : z < a i
    · simp only [d, ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr h.le)]
      nlinarith only [mul_le_mul_of_nonneg_left (neg_le_abs (y - a i)) (hw i)]
    · simp only [d, ite_eq_right h, mul_zero, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),
        abs_of_nonneg (sub_nonneg.mpr ((le_of_not_gt h).trans hy))]
      exact le_of_eq (by ring)
  constructor
  · intro hm
    obtain ⟨t, ht, hgap⟩ := exists_right_step a z
    have eq (i : ι) : w i * |t - a i| - w i * |z - a i| = d i * (t - z) := by
      have := hgap i
      grind [abs_of_nonneg, abs_of_nonpos]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ eq i)
    rw [sum_sub_distrib, ← sum_mul] at he
    have hs : 0 ≤ (∑ i, d i) * (t - z) := by linarith [hm t ht.le]
    have hd := nonneg_of_mul_nonneg_left hs (sub_pos.mpr ht)
    linarith [ds]
  · intro h y hy
    have H := sum_le_sum (s := Finset.univ) (fun i _ ↦ bound y hy i)
    rw [← sum_mul, ds, sum_sub_distrib] at H
    linarith only [H, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

private theorem weighted_abs_neg {ι : Type*} [Fintype ι] (w a : ι → ℝ) (x : ℝ) :
    (∑ i, w i * |-x - -a i|) = ∑ i, w i * |x - a i| := by
  simp only [neg_sub_neg, abs_sub_comm (a _) x]

/-- A finite nonnegatively weighted absolute-deviation sum is minimized at z exactly when
at most half the total weight lies strictly on each side of z. -/
theorem isMinOn_sum_weighted_abs_iff {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : ℝ) :
    IsMinOn (fun y ↦ ∑ i, w i * |y - a i|) univ z ↔
      2 * (∑ i, if a i < z then w i else 0) ≤ ∑ i, w i ∧
      2 * (∑ i, if z < a i then w i else 0) ≤ ∑ i, w i := by
  have right := isMinOn_Ici_sum_weighted_abs_iff w a hw z
  have left := isMinOn_Ici_sum_weighted_abs_iff w (fun i ↦ -a i) hw (-z)
  simp only [isMinOn_iff, mem_Ici, neg_lt_neg_iff] at left right
  rw [isMinOn_iff]
  constructor
  · intro h
    refine ⟨left.mp ?_, right.mp (fun y _ ↦ h y (mem_univ _))⟩
    intro y _
    rw [weighted_abs_neg, ← neg_neg y, weighted_abs_neg]
    exact h (-y) (mem_univ _)
  · rintro ⟨hl, hr⟩ y _
    rcases le_total z y with h | h
    · exact right.mpr hr y h
    · simpa only [weighted_abs_neg] using left.mpr hl (-y) (neg_le_neg h)

end TauCeti
