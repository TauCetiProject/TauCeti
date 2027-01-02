/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Interval integrals of antiperiodic functions

A function `f : ℝ → E` is antiperiodic with antiperiod `c` when `f (x + c) = -f x` for all `x`.
Translating an interval by `c` then negates the integral of `f` over it
(`Function.Antiperiodic.intervalIntegral_add_eq_neg`), and the integral of `f` over any interval
of length `2 * c`, a period of `f`, vanishes
(`Function.Antiperiodic.intervalIntegral_add_two_mul_eq_zero`). These are the half-period
integration rules for functions such as `sin` with `c = π`. An antiperiodic function that is
interval integrable over `[0, c]` is interval integrable over every bounded interval
(`Function.Antiperiodic.intervalIntegrable₀`).

The integral of an antiperiodic function with `‖f x‖ ≤ C` almost everywhere over an interval of any
length is at most `|c| * C` in norm (`Function.Antiperiodic.norm_intervalIntegral_le`), so its
primitives are bounded.

The integration rules need no integrability hypothesis. The first is a change of variables, and
the second is the case of the multiplier `-1` and two periods of
`intervalIntegral.integral_add_nsmul_eq_geom_sum_smul`, whose coefficient `1 + (-1)` is zero.
-/

public section

open MeasureTheory Set

namespace Function.Antiperiodic

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {c : ℝ}

section Integral

variable [NormedSpace ℝ E]

/-- Translating the interval of integration by an antiperiod negates the integral. -/
theorem intervalIntegral_add_eq_neg (h : Antiperiodic f c) (a b : ℝ) :
    ∫ x in a + c..b + c, f x = -∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ => h x

/-- An antiperiodic function integrates to zero over every interval whose length is twice the
antiperiod. -/
theorem intervalIntegral_add_two_mul_eq_zero (h : Antiperiodic f c) (a : ℝ) :
    ∫ x in a..a + 2 * c, f x = 0 := by
  have h2 := intervalIntegral.integral_add_nsmul_eq_geom_sum_smul (f := f) (T := c)
    (c := (-1 : ℝ)) (fun x => by rw [h x, neg_one_smul]) a 2
  simpa [Finset.sum_range_succ, nsmul_eq_mul] using h2

end Integral

/-- An antiperiodic function that is interval integrable over one antiperiod `[0, c]` is interval
integrable over every bounded interval. This is the antiperiodic counterpart of
`Function.Periodic.intervalIntegrable₀`. -/
theorem intervalIntegrable₀ [IsAddTorsionFree E] (h : Antiperiodic f c)
    (hf : IntervalIntegrable f volume 0 c) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [antiperiodic_zero_iff.1 h]
    exact intervalIntegrable_const
  · have hf' : IntervalIntegrable f volume c (2 * c) := by
      simpa only [h.sub_eq, neg_neg, Pi.neg_def, zero_add, ← two_mul] using
        (hf.comp_sub_right c).neg
    exact h.periodic_two_mul.intervalIntegrable₀ (mul_ne_zero two_ne_zero hc) (hf.trans hf') a b

/-- If an antiperiodic function with antiperiod `c` is bounded in norm by `C` almost everywhere,
then its integral over every interval `[a, b]`, of any length, is at most `|c| * C` in norm. -/
theorem norm_intervalIntegral_le [NormedSpace ℝ E] (h : Antiperiodic f c) {C : ℝ}
    (hC : ∀ᵐ x, ‖f x‖ ≤ C) (a b : ℝ) : ‖∫ x in a..b, f x‖ ≤ |c| * C := by
  have hC0 : 0 ≤ C := hC.exists.elim fun _ hx ↦ (norm_nonneg _).trans hx
  have hshort {u v : ℝ} (huv : |v - u| ≤ |c|) : ‖∫ x in u..v, f x‖ ≤ |c| * C :=
    (intervalIntegral.norm_integral_le_of_norm_le_const_ae (hC.mono fun x hx _ ↦ hx)).trans <| by
      rw [mul_comm]; gcongr
  wlog hc : 0 < c generalizing c
  · rcases (not_lt.mp hc).eq_or_lt with rfl | hc
    · have hf : f = 0 := funext fun x ↦ by
        simpa [eq_neg_iff_add_eq_zero, ← two_smul ℝ] using h x
      simp [hf]
    · simpa using this (c := -c) h.neg (by simpa) (neg_pos.mpr hc)
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact this b a (le_of_not_ge hab)
  by_cases hi : IntervalIntegrable f volume a b
  swap
  · rw [intervalIntegral.integral_undef hi, norm_zero]
    positivity
  rcases le_total b (a + c) with hb | hb
  · exact hshort (by rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_pos hc]; linarith)
  -- `f` is integrable on `[a, a + c]`, hence on every bounded interval
  have hc2 : 0 < 2 * c := by positivity
  have hi₁ : IntervalIntegrable f volume a (a + c) :=
    hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by linarith) hb))
  have hi₂ : IntervalIntegrable f volume (a + c) (a + 2 * c) := by
    simpa only [h.sub_eq, neg_neg, Pi.neg_def, two_mul, add_assoc] using (hi₁.comp_sub_right c).neg
  have hall := h.periodic_two_mul.intervalIntegrable hc2.ne' (hi₁.trans hi₂)
  -- remove full periods, and compare the rest with the nearer end of the period `[a, a + 2c]`
  set e := toIcoMod hc2 a b
  obtain ⟨he₁, he₂⟩ := toIcoMod_mem_Ico hc2 a b
  have heb : ∫ x in e..b, f x = 0 := by
    rw [← toIcoMod_add_toIcoDiv_zsmul hc2 a b, h.periodic_two_mul.intervalIntegral_add_zsmul_eq _ _
      hall, h.intervalIntegral_add_two_mul_eq_zero, smul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hall a e) (hall e b), heb, add_zero]
  rcases le_total e (a + c) with he | he
  · exact hshort (by rw [abs_of_nonneg (sub_nonneg.mpr he₁), abs_of_pos hc]; linarith)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hall a e)
      (hall e (a + 2 * c))
    rw [h.intervalIntegral_add_two_mul_eq_zero] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    exact hshort (by rw [abs_of_nonneg (sub_nonneg.mpr he₂.le), abs_of_pos hc]; linarith)

end Function.Antiperiodic
