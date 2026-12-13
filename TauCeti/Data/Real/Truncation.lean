/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Indicator

/-!
# Truncating real numbers

Truncating two reals to `[-r, r]` does not increase the positive part of their sum
(`ENNReal.ofReal_max_neg_min_add_max_neg_min_le`), and a fixed real number is eventually unchanged
by truncation to `[-n, n]` as `n → ∞` (`Real.eventually_max_neg_min_eq`).

The closed-interval cutoff `Real.truncOne` is `x` on `[-1, 1]` and `0` outside. Its branch
simp lemmas, absolute-value bounds, measurability and continuity away from `|x| = 1` support
truncated moments and Lévy–Khintchine triplets. It differs from the continuous truncation
`max (-1) (min x 1)` by at most `min 1 (x ^ 2)` (`Real.abs_max_neg_min_sub_truncOne_le`).

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151, and Theorem 7.14, p. 157 (with `h = 1`).
-/

public section

/-- Truncating two reals to `[-r, r]` does not increase the positive part of their sum. -/
theorem ENNReal.ofReal_max_neg_min_add_max_neg_min_le {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    ENNReal.ofReal (max (-r) (min a r) + max (-r) (min b r)) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_le_ofReal_iff']
  rcases le_total 0 (a + b) with h | h
  · left
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · right
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- A real number is eventually unchanged by truncation to `[-n, n]`. -/
theorem Real.eventually_max_neg_min_eq (a : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, max (-(n : ℝ)) (min a n) = a := by
  obtain ⟨N, hN⟩ := exists_nat_ge |a|
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hle : |a| ≤ n := hN.trans (Nat.cast_le.2 hn)
  simp only [min_eq_left (abs_le.1 hle).2, max_eq_right (abs_le.1 hle).1]

noncomputable section

open MeasureTheory Set

namespace Real

/-- The truncation `x 1{|x| ≤ 1}`: `x` on `[-1, 1]` and `0` outside. -/
def truncOne (x : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator id x

/-- The defining formula of `truncOne`. -/
theorem truncOne_def (x : ℝ) : truncOne x = (Icc (-1 : ℝ) 1).indicator id x := (rfl)

/-- `truncOne x` is `x` if `|x| ≤ 1` and `0` otherwise. -/
theorem truncOne_eq_ite (x : ℝ) : truncOne x = if |x| ≤ 1 then x else 0 := by
  simp [truncOne_def, indicator_apply, abs_le]

/-- `truncOne x = x` for `|x| ≤ 1`. -/
@[simp]
theorem truncOne_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : truncOne x = x := by
  simp [truncOne_eq_ite, hx]

/-- `truncOne x = 0` for `1 < |x|`. -/
@[simp]
theorem truncOne_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : truncOne x = 0 := by
  simp [truncOne_eq_ite, hx.not_ge]

/-- The truncation is bounded by `1`: `|truncOne x| ≤ 1`. -/
@[simp]
theorem abs_truncOne_le_one (x : ℝ) : |truncOne x| ≤ 1 := by
  rw [← norm_eq_abs, truncOne_def, norm_indicator_eq_indicator_norm]
  exact indicator_apply_le' (fun hx ↦ by simpa [abs_le] using hx) fun _ ↦ zero_le_one

/-- The truncation does not increase the absolute value: `|truncOne x| ≤ |x|`. -/
theorem abs_truncOne_le_abs (x : ℝ) : |truncOne x| ≤ |x| := by
  simpa only [norm_eq_abs, truncOne_def, id_eq] using
    norm_indicator_le_norm_self (s := Icc (-1 : ℝ) 1) id x

/-- The truncation is measurable. -/
@[fun_prop]
theorem measurable_truncOne : Measurable truncOne :=
  measurable_id.indicator measurableSet_Icc

/-- The truncation is continuous away from the boundary `|x| = 1`. -/
@[fun_prop]
theorem continuousAt_truncOne {x : ℝ} (hx : |x| ≠ 1) : ContinuousAt truncOne x := by
  rw [funext truncOne_def]
  apply continuous_id.continuousOn.continuousAt_indicator
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> rintro rfl <;> norm_num at hx

/-- The continuous truncation `max (-1) (min x 1)` agrees with `truncOne` on `[-1, 1]` and has
modulus `1` outside, so the two differ by at most `min 1 (x ^ 2)`. -/
theorem abs_max_neg_min_sub_truncOne_le (x : ℝ) :
    |max (-1) (min x 1) - truncOne x| ≤ min 1 (x ^ 2) := by
  rcases le_or_gt |x| 1 with hx | hx
  · rw [truncOne_of_abs_le_one hx, min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1,
      sub_self, abs_zero]
    positivity
  · have h1 : min 1 (x ^ 2) = 1 := min_eq_left (by nlinarith [sq_abs x, abs_nonneg x])
    rw [truncOne_of_one_lt_abs hx, sub_zero, h1]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

end Real
