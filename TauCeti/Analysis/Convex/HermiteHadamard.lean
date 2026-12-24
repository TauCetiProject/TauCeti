/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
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
* `ConvexOn.intervalIntegral_le_sub_mul_endpoints`: the upper bound without normalization.
* `ConvexOn.sum_mul_le_intervalIntegral_midpoint`: the lower bound summed over separated
  centered intervals.
* `ConvexOn.isBigO_sq_of_integrableOn_div_sq`: a convex function `φ` with `φ(t) / t²` integrable at
  infinity is `O(t²)`.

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

open Set MeasureTheory Filter Asymptotics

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

/-- The integral of a convex function on an ordered interval is at most the width times the mean
of its values at the endpoints. This is the upper Hermite–Hadamard bound without normalization. -/
theorem ConvexOn.intervalIntegral_le_sub_mul_endpoints (hφ : ConvexOn ℝ (Icc a b) φ)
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

/-- **A convex function integrable against `t⁻²` grows at most quadratically.** If `φ` is convex on
`[Y, ∞)` and `φ(t) / t²` is integrable on `(Y, ∞)`, then `φ(t) = O(t²)` as `t → ∞`. -/
theorem ConvexOn.isBigO_sq_of_integrableOn_div_sq {Y : ℝ} (hφ : ConvexOn ℝ (Ici Y) φ)
    (hint : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi Y)) : φ =O[atTop] fun t ↦ t ^ 2 := by
  set C : ℝ := ∫ t in Ioi Y, |φ t / t ^ 2|
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  set D : ℝ := φ (Y + 1) - φ Y
  refine IsBigO.of_bound (2 * C + (|φ (Y + 1)| + |D| * (1 + |Y + 1|)))
    (eventually_atTop.mpr ⟨max (Y + 2) 2, fun y hy ↦ ?_⟩)
  have hy1 : Y + 2 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  -- above, `φ(y)` is at most the mean of `φ` over `[y - 1, y + 1]`
  have hupper : φ y ≤ 2 * C * y ^ 2 := by
    have hconv : ConvexOn ℝ (Icc (y - 1) (y + 1)) φ :=
      hφ.subset (fun t ht ↦ mem_Ici.mpr (by linarith [ht.1])) (convex_Icc _ _)
    have hsub : Ioc (y - 1) (y + 1) ⊆ Ioi Y := fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1])
    have hmid := hconv.sub_mul_le_intervalIntegral_midpoint (by linarith)
    rw [show (y - 1 + (y + 1)) / 2 = y by ring, show y + 1 - (y - 1) = 2 by ring,
      intervalIntegral.integral_of_le (by linarith)] at hmid
    have hle : ∫ t in Ioc (y - 1) (y + 1), φ t ≤ (y + 1) ^ 2 * C := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on (hconv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hint.mono_set hsub).abs.const_mul _) measurableSet_Ioc fun t ht ↦ ?_).trans
        (setIntegral_mono_set (hint.abs.const_mul _) (.of_forall fun t ↦ by positivity)
          (.of_forall hsub))
      have ht0 : 0 < t := by linarith [ht.1]
      rw [abs_div, abs_of_pos (pow_pos ht0 2), mul_div_assoc', le_div_iff₀ (pow_pos ht0 2)]
      calc φ t * t ^ 2 ≤ |φ t| * (y + 1) ^ 2 := by
            gcongr
            exacts [le_abs_self _, ht.2]
        _ = (y + 1) ^ 2 * |φ t| := mul_comm _ _
    nlinarith [mul_nonneg hC (by nlinarith : (0 : ℝ) ≤ 4 * y ^ 2 - (y + 1) ^ 2)]
  -- below, `φ` lies above the line through its values at `Y` and `Y + 1`
  have hlower : -((|φ (Y + 1)| + |D| * (1 + |Y + 1|)) * y ^ 2) ≤ φ y := by
    have hslope : D * (y - (Y + 1)) ≤ φ y - φ (Y + 1) := by
      have h := hφ.slope_mono_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : Y ≤ y))
        (lt_add_one Y) (by linarith : Y + 1 < y)
      rwa [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at h
    have hsq : 1 ≤ y ^ 2 := by nlinarith
    have hlin : y - (Y + 1) ≤ (1 + |Y + 1|) * y ^ 2 := by
      nlinarith [neg_abs_le (Y + 1), le_mul_of_one_le_right (abs_nonneg (Y + 1)) hsq]
    have hD : -(|D| * ((1 + |Y + 1|) * y ^ 2)) ≤ D * (y - (Y + 1)) :=
      (neg_le_neg (mul_le_mul_of_nonneg_left hlin (abs_nonneg D))).trans <| by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le D) (by linarith)
    linarith [neg_abs_le (φ (Y + 1)), le_mul_of_one_le_right (abs_nonneg (φ (Y + 1))) hsq]
  rw [Real.norm_of_nonneg (sq_nonneg y), Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ 2 * C * y ^ 2 := by positivity
  have h2 : 0 ≤ (|φ (Y + 1)| + |D| * (1 + |Y + 1|)) * y ^ 2 := by positivity
  constructor <;> linarith
