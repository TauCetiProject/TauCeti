/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen

/-!
# The Hermite–Hadamard inequality

For `a < b` and a function `φ` convex on `[a, b]`, the mean value of `φ` over `[a, b]` lies
between its value at the midpoint and the mean of its values at the endpoints:

`φ ((a + b) / 2) ≤ (b - a)⁻¹ ∫_a^b φ ≤ (φ a + φ b) / 2`.

A convex function on `[a, b]` need not be continuous at the endpoints, but it is bounded there and
continuous on `(a, b)`, so it is integrable on `[a, b]`; this is part of the results below and not
a hypothesis.

## Main results

* `ConvexOn.two_mul_apply_add_div_two_le`, `ConvexOn.add_apply_add_sub_le`: for `x ∈ [a, b]`,
  `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b`.
* `ConvexOn.integrableOn_Icc`, `ConcaveOn.integrableOn_Icc`: a function convex (or concave) on
  `[a, b]` is integrable on `[a, b]`.
* `ConvexOn.intervalIntegrable`, `ConcaveOn.intervalIntegrable`: the same for interval integrals.
* `TauCeti.hermite_hadamard`: the Hermite–Hadamard inequality.

## References

* P. S. Bullen, *A Dictionary of Inequalities*, Chapter I, Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open Set MeasureTheory

variable {a b x : ℝ} {φ : ℝ → ℝ}

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`, the value at the midpoint is at most the mean of
the values at `x` and at its reflection `a + b - x`: `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x)`. -/
theorem ConvexOn.two_mul_apply_add_div_two_le (hφ : ConvexOn ℝ (Icc a b) φ) (hx : x ∈ Icc a b) :
    2 * φ ((a + b) / 2) ≤ φ x + φ (a + b - x) := by
  have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hφ.2 hx hx' (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (a + b - x) = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`, the values at `x` and at its reflection
`a + b - x` add up to at most `φ a + φ b`. -/
theorem ConvexOn.add_apply_add_sub_le (hφ : ConvexOn ℝ (Icc a b) φ) (hx : x ∈ Icc a b) :
    φ x + φ (a + b - x) ≤ φ a + φ b := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · subst hab
    obtain rfl : x = a := le_antisymm hx.2 hx.1
    simp
  -- Write `x = (1 - t) a + t b`; then `a + b - x = t a + (1 - t) b`, and the two chord bounds
  -- add up to `φ a + φ b`.
  have hba : 0 < b - a := sub_pos.2 hab
  set t := (x - a) / (b - a) with ht
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.2 hx.1) hba.le
  have ht₁ : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one hba]; linarith [hx.2]
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have h₁ := hφ.2 ha hb ht₁ ht₀ (by ring)
  have h₂ := hφ.2 ha hb ht₀ ht₁ (by ring)
  have e₁ : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, ht]; field_simp; ring
  have e₂ : t • a + (1 - t) • b = a + b - x := by
    simp only [smul_eq_mul, ht]; field_simp; ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- A function convex on `[a, b]` is integrable on `[a, b]`. -/
theorem ConvexOn.integrableOn_Icc (hφ : ConvexOn ℝ (Icc a b) φ) : IntegrableOn φ (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have hcont : ContinuousOn φ (Ioo a b) := by
    simpa only [interior_Icc] using hφ.continuousOn_interior
  -- `φ` lies below `max (φ a) (φ b)` and, by `two_mul_apply_add_div_two_le`, above
  -- `2 φ ((a + b) / 2) - max (φ a) (φ b)`.
  refine IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
    (max |φ a| |φ b| + 2 * |φ ((a + b) / 2)|) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
  have hy' := Ioo_subset_Icc_self hy
  have hy'' : a + b - y ∈ Icc a b := ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have h₁ := hφ.le_max_of_mem_Icc ha hb hy'
  have h₂ := hφ.le_max_of_mem_Icc ha hb hy''
  have h₃ := hφ.two_mul_apply_add_div_two_le hy'
  have h₄ : max (φ a) (φ b) ≤ max |φ a| |φ b| := max_le_max (le_abs_self _) (le_abs_self _)
  have h₅ := neg_abs_le (φ ((a + b) / 2))
  have h₆ := abs_nonneg (φ ((a + b) / 2))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- A function concave on `[a, b]` is integrable on `[a, b]`. -/
theorem ConcaveOn.integrableOn_Icc (hφ : ConcaveOn ℝ (Icc a b) φ) : IntegrableOn φ (Icc a b) := by
  simpa using hφ.neg.integrableOn_Icc.neg

/-- A function convex on `[a, b]` (in either order) is interval integrable on `a..b`. -/
theorem ConvexOn.intervalIntegrable (hφ : ConvexOn ℝ (uIcc a b) φ) :
    IntervalIntegrable φ volume a b :=
  -- `uIcc a b` is by definition `Icc (a ⊓ b) (a ⊔ b)`.
  (ConvexOn.integrableOn_Icc (a := a ⊓ b) (b := a ⊔ b) hφ).intervalIntegrable

/-- A function concave on `[a, b]` (in either order) is interval integrable on `a..b`. -/
theorem ConcaveOn.intervalIntegrable (hφ : ConcaveOn ℝ (uIcc a b) φ) :
    IntervalIntegrable φ volume a b :=
  (ConcaveOn.integrableOn_Icc (a := a ⊓ b) (b := a ⊔ b) hφ).intervalIntegrable

namespace TauCeti

/-- **The Hermite–Hadamard inequality**: for `a < b` and `φ` convex on `[a, b]`, the mean value
of `φ` over `[a, b]` lies between `φ ((a + b) / 2)` and `(φ a + φ b) / 2`. -/
theorem hermite_hadamard (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ (φ a + φ b) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hi : IntervalIntegrable φ volume a b :=
    ConvexOn.intervalIntegrable (by rwa [uIcc_of_le hab.le])
  have hi' : IntervalIntegrable (fun x ↦ φ (a + b - x)) volume a b := by
    simpa using (hi.comp_sub_left (a + b)).symm
  -- Reflecting `x ↦ a + b - x` preserves the integral, so the integral of
  -- `φ x + φ (a + b - x)` is twice that of `φ`.
  have h₂ : ∫ x in a..b, (φ x + φ (a + b - x)) = 2 * ∫ x in a..b, φ x := by
    rw [intervalIntegral.integral_add hi hi', intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left]
    ring
  have hlow := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hi')
    fun x hx ↦ hφ.two_mul_apply_add_div_two_le hx
  have hup := intervalIntegral.integral_mono_on hab.le (hi.add hi') intervalIntegrable_const
    fun x hx ↦ hφ.add_apply_add_sub_le hx
  rw [h₂, intervalIntegral.integral_const, smul_eq_mul] at hlow hup
  constructor
  · rw [le_inv_mul_iff₀ hba]
    nlinarith
  · rw [inv_mul_le_iff₀ hba]
    nlinarith

end TauCeti
