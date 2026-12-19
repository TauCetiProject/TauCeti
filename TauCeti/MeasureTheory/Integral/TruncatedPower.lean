/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
public import TauCeti.Analysis.SpecialFunctions.TruncatedPower
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating truncated powers in the breakpoint

For nodes in `[a, b]`, integrating the truncated power of degree `k` over breakpoints in
`[a, b)` gives the shifted monomial `(· - a) ^ (k + 1) / (k + 1)`. This commutes with
iterated derivatives and divided differences through order `k`, including at repeated nodes.
The divided difference formula is used to compute B-spline integrals.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For `y ∈ [a, b]` and `n ≤ k`, the order-`n` derivative in `y` of the truncated
power is integrable in the breakpoint over `[a, b)`. Its integral is the corresponding
derivative of `(y - a) ^ (k + 1)` divided by `k + 1`. -/
theorem integrableOn_and_integral_iteratedDeriv_truncatedPower {a b y : ℝ} (hy : y ∈ Icc a b)
    {n k : ℕ} (hn : n ≤ k) :
    IntegrableOn (fun x => iteratedDeriv n (truncatedPower x k) y) (Ico a b) ∧
      (∫ x in Ico a b, iteratedDeriv n (truncatedPower x k) y) =
        iteratedDeriv n (fun z => (z - a) ^ (k + 1)) y / (k + 1) := by
  have he : (fun x => iteratedDeriv n (truncatedPower x k) y) =
      (Iio y).indicator (fun x => (k.descFactorial n : ℝ) * (y - x) ^ (k - n)) := by
    ext x
    simp [indicator_apply, iteratedDeriv_truncatedPower]
  have hcut : Ico a b ∩ Iio y = Ico a y := by rw [Ico_inter_Iio, min_eq_right hy.2]
  rw [he, integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, inter_comm, hcut]
  refine ⟨(by fun_prop : Continuous (fun x => (k.descFactorial n : ℝ) *
    (y - x) ^ (k - n))).integrableOn_Icc.mono_set Ico_subset_Icc_self, ?_⟩
  rw [setIntegral_indicator measurableSet_Iio, hcut, integral_const_mul,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1]
  have hint := integral_sub_rpow
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg (k - n))) a y
  simp only [← Nat.cast_add_one, Real.rpow_natCast] at hint
  rw [hint, Nat.cast_add_one]
  simp only [iteratedDeriv_comp_sub_const n (fun z : ℝ => z ^ (k + 1)), iteratedDeriv_pow]
  have hd := Nat.succ_descFactorial k n
  rw [Nat.succ_sub hn] at hd ⊢
  have hcast : ((k - n : ℕ) + 1 : ℝ) * (k + 1).descFactorial n =
      (k + 1 : ℝ) * k.descFactorial n := by exact_mod_cast hd
  field_simp
  linear_combination -(y - a) ^ (k - n + 1) * hcast

/-- For nodes in `[a, b]` and `n ≤ k`, the order-`n` divided difference of the truncated
power is integrable in the breakpoint over `[a, b)`. Its integral is the corresponding
divided difference of `(· - a) ^ (k + 1)` divided by `k + 1`. Nodes may repeat. -/
theorem integrableOn_and_integral_dividedDifference_truncatedPower {a b : ℝ} {n k : ℕ}
    (hn : n ≤ k) {τ : Fin (n + 1) → ℝ} (hτ : ∀ j, τ j ∈ Icc a b) :
    IntegrableOn (fun x => dividedDifference (truncatedPower x k) n τ) (Ico a b) ∧
      (∫ x in Ico a b, dividedDifference (truncatedPower x k) n τ) =
        dividedDifference (fun z => (z - a) ^ (k + 1)) n τ / (k + 1) := by
  -- For division by a constant, the IntegrableOn goal is integrability for the
  -- restricted measure.
  induction n with
  | zero =>
    simpa only [dividedDifference_zero, iteratedDeriv_zero] using
      integrableOn_and_integral_iteratedDeriv_truncatedPower (hτ 0) hn
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 1))
    · obtain ⟨hi, he⟩ := integrableOn_and_integral_iteratedDeriv_truncatedPower (hτ 0) hn
      simp_rw [dividedDifference_succ_of_eq _ h]
      refine ⟨hi.integrable.div_const _, ?_⟩
      rw [integral_div, he, div_right_comm]
    · obtain ⟨hit, het⟩ := ih (Nat.le_of_succ_le hn) (τ := Fin.tail τ)
        (fun j => by rw [Fin.tail_def]; exact hτ _)
      obtain ⟨hii, hei⟩ := ih (Nat.le_of_succ_le hn) (τ := Fin.init τ)
        (fun j => by rw [Fin.init_def]; exact hτ _)
      simp_rw [dividedDifference_succ_of_ne _ h]
      refine ⟨(hit.fun_sub hii).integrable.div_const _, ?_⟩
      rw [integral_div, integral_sub hit.integrable hii.integrable, het, hei,
        ← sub_div, div_right_comm]

end TauCeti
