/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Barycenter.Unit
import Mathlib.Data.Fintype.Lattice

/-!
# Weighted medians for singleton Gromov–Wasserstein barycenters

A finite weighted sum of absolute deviations is minimized exactly where neither open half-line
has more than half the total weight. Input values may coincide and weights may vanish.
For singleton Gromov–Wasserstein inputs at exponent one, the same condition characterizes
all feasible joint minimizers, for every entropy coefficient.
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

private theorem right_min_iff {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : ℝ) :
    (∀ y, z ≤ y → (∑ i, w i * |z - a i|) ≤ ∑ i, w i * |y - a i|) ↔
      2 * (∑ i, if z < a i then w i else 0) ≤ ∑ i, w i := by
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
      ring_nf
      exact le_rfl
  constructor
  · intro hm
    obtain ⟨t, ht, hgap⟩ := exists_right_step a z
    have eq (i : ι) : w i * |t - a i| - w i * |z - a i| = d i * (t - z) := by
      by_cases h : z < a i
      · simp only [d, ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr h.le),
          abs_of_nonpos (sub_nonpos.mpr (hgap i h))]
        ring
      · simp only [d, ite_eq_right h, mul_zero, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),
          abs_of_nonneg (sub_nonneg.mpr ((le_of_not_gt h).trans ht.le))]
        ring
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ eq i)
    rw [sum_sub_distrib, ← sum_mul] at he
    have hs : 0 ≤ (∑ i, d i) * (t - z) := by linarith [hm t ht.le]
    have hd := nonneg_of_mul_nonneg_left hs (sub_pos.mpr ht)
    linarith [ds]
  · intro h y hy
    have H := sum_le_sum (s := Finset.univ) (fun i _ ↦ bound y hy i)
    rw [← sum_mul, ds, sum_sub_distrib] at H
    linarith only [H, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

/-- A finite nonnegatively weighted absolute-deviation sum is minimized at z exactly when
at most half the total weight lies strictly on each side of z. -/
theorem isMinOn_sum_weighted_abs_iff {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : ℝ) :
    IsMinOn (fun y ↦ ∑ i, w i * |y - a i|) univ z ↔
      2 * (∑ i, if a i < z then w i else 0) ≤ ∑ i, w i ∧
      2 * (∑ i, if z < a i then w i else 0) ≤ ∑ i, w i := by
  have refl (x b : ℝ) : |-x - -b| = |x - b| := by rw [← abs_neg]; congr 1; ring
  have left := right_min_iff w (fun i ↦ -a i) hw (-z)
  simp only [neg_lt_neg_iff] at left
  rw [isMinOn_iff]
  constructor
  · intro h
    refine ⟨left.mp ?_, (right_min_iff w a hw z).mp (fun y _ ↦ h y (mem_univ _))⟩
    intro y _
    simpa only [refl, neg_neg] using (show (∑ i, w i * |-z - -a i|) ≤
      ∑ i, w i * |-(-y) - -a i| by simpa only [refl] using h (-y) (mem_univ _))
  · rintro ⟨hl, hr⟩ y _
    rcases le_total z y with h | h
    · exact (right_min_iff w a hw z).mpr hr y h
    · simpa only [refl] using left.mpr hl (-y) (neg_le_neg h)

/-- For singleton inputs and exponent one, a feasible joint solution minimizes the regularized
GW objective exactly when its kernel value is a weighted median of the input values. -/
theorem isMinOn_singletonGW_one_iff_weightedMedian {ι J : Type*} [Fintype ι] [Unique ι]
    [Fintype J] {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, Unique (η j)] (ε : ℝ)
    (w : PMF J) (μ : PMF ι) (ν : ∀ j, PMF (η j)) (A : ∀ j, η j × η j → ℝ)
    (x : (ι × ι → ℝ) × (∀ j, ι × η j → ℝ)) (hx : ∀ j, x.2 j ∈ RealPlans μ (ν j)) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective 1 ε w μ ν A)
      {y | ∀ j, y.2 j ∈ RealPlans μ (ν j)} x ↔
      (∑ j, if A j default < x.1 default then (w j).toReal else 0) ≤ 1 / 2 ∧
      (∑ j, if x.1 default < A j default then (w j).toReal else 0) ≤ 1 / 2 := by
  rw [isMinOn_finiteGromovWassersteinBarycenterObjective_unique_iff _ _ _ _ _ _ _ hx]
  simp only [Real.rpow_one]
  rw [isMinOn_sum_weighted_abs_iff (fun j ↦ (w j).toReal) (fun j ↦ A j default)
    (fun _ ↦ ENNReal.toReal_nonneg), w.sum_toReal_eq_one]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

end TauCeti
