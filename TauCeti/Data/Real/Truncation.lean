/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Indicator

/-!
# Truncating real numbers

Truncating two reals to `[-r, r]` does not increase the positive part of their sum
(`ENNReal.ofReal_max_neg_min_add_max_neg_min_le`), and a fixed real number is eventually unchanged
by truncation to `[-n, n]` as `n → ∞` (`Real.eventually_max_neg_min_eq`), and by truncation from
below at `-n` (`Real.eventually_max_neg_eq`).

The closed-interval cutoff `Real.truncate c` is `x` on `[-c, c]` and `0` outside. Its branch
simp lemmas, absolute-value bounds, behaviour under reflection and dilation
(`Real.truncate_neg`, `Real.truncate_mul`, `Real.truncate_mul_abs_div`), measurability and
continuity away from `|x| = c` support
truncated moments, the three-series theorem and (at level one) Lévy–Khintchine triplets. On
`[0, ∞)` it is the indicator of `(0, c]` (`Real.truncate_eq_indicator_Ioc_of_nonneg`), the form
used for measures without negative jumps. At level one it differs by at most `min 1 (x ^ 2)` both
from the continuous truncation `max (-1) (min x 1)` (`Real.abs_max_neg_min_sub_truncate_one_le`)
and from `sin x` (`Real.abs_truncate_one_sub_sin_le`).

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

/-- A real number is eventually unchanged by truncation from below at `-n`. -/
theorem Real.eventually_max_neg_eq (a : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, max a (-(n : ℝ)) = a :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop (-a)).mono fun _ hn ↦ max_eq_left (neg_le.1 hn)

noncomputable section

open MeasureTheory Set

namespace Real

/-- Keep `x` when `|x| ≤ c` and return zero otherwise. For `c ≥ 0` this retains both endpoints
of `[-c, c]`. Mathlib’s `ProbabilityTheory.truncation` uses the half-open interval `(-c, c]`. -/
def truncate (c : ℝ) : ℝ → ℝ := (Icc (-c) c).indicator id

/-- The closed-interval indicator formula for truncation. -/
theorem truncate_def (c : ℝ) : truncate c = (Icc (-c) c).indicator id := (rfl)

/-- The value of the closed-interval truncation. -/
theorem truncate_apply (c x : ℝ) : truncate c x = if |x| ≤ c then x else 0 := by
  simp [truncate_def, indicator_apply, abs_le]

/-- Values on or inside the boundary survive truncation. -/
@[simp] theorem truncate_of_abs_le {c x : ℝ} (h : |x| ≤ c) : truncate c x = x := by
  rw [truncate_apply, ite_eq_left h]

/-- Values strictly outside the boundary are discarded. -/
@[simp] theorem truncate_of_lt_abs {c x : ℝ} (h : c < |x|) : truncate c x = 0 := by
  rw [truncate_apply, ite_eq_right h.not_ge]

/-- At a nonnegative point, the closed-interval truncation is the indicator of `(0, c]`. -/
theorem truncate_eq_indicator_Ioc_of_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    truncate c x = (Ioc 0 c).indicator id x := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp [truncate_apply]
  · simp [truncate_apply, indicator_apply, abs_of_pos hx0, hx0]

/-- Every truncation fixes zero. -/
@[simp] theorem truncate_apply_zero (c : ℝ) : truncate c 0 = 0 := by
  simp [truncate_apply]

/-- At level zero the truncation vanishes identically. -/
@[simp] theorem truncate_zero : truncate 0 = 0 := by
  ext x
  simp [truncate_apply]

/-- A nonnegative number is its truncation at `c` plus the tail indicator over `(c, ∞)`. -/
theorem truncate_add_indicator_Ioi_eq_self_of_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    truncate c x + (Ioi c).indicator (fun y : ℝ => y) x = x := by
  rw [truncate_eq_indicator_Ioc_of_nonneg c hx]
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · by_cases hxc : c < x
    · have hnot : x ∉ Ioc 0 c := fun h => not_lt_of_ge h.2 hxc
      have hmem : x ∈ Ioi c := mem_Ioi.mpr hxc
      rw [indicator_of_notMem hnot, indicator_of_mem hmem]
      simp
    · have hle : x ≤ c := le_of_not_gt hxc
      have hmem : x ∈ Ioc 0 c := mem_Ioc.mpr ⟨hx0, hle⟩
      have hnot : x ∉ Ioi c := not_lt.mpr hle
      rw [indicator_of_mem hmem, indicator_of_notMem hnot]
      simp
/-- Truncation is an odd function of the observation. -/
@[simp] theorem truncate_neg (c x : ℝ) : truncate c (-x) = -truncate c x := by
  simp only [truncate_apply, abs_neg]
  split_ifs <;> simp

/-- Truncating a multiple `a x` at level `c` is the multiple by `a` of truncating `x` at level
`c / |a|`. For `a = 0` both sides are `0`. -/
theorem truncate_mul (c a x : ℝ) : truncate c (a * x) = a * truncate (c / |a|) x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · simp only [truncate_apply, abs_mul, le_div_iff₀' (abs_pos.2 ha), mul_ite, mul_zero]

/-- Dividing a truncation by a level: `truncate (c * |B|) x / B = truncate c (x / B)`. -/
theorem truncate_mul_abs_div (c B x : ℝ) :
    truncate (c * |B|) x / B = truncate c (x / B) := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have hBabs : |B| ≠ 0 := (abs_pos.mpr hB).ne'
    have hX : x = B * (x / B) := by field_simp [hB]
    rw [hX, truncate_mul, show c * |B| / |B| = c by field_simp [hBabs]]
    field_simp [hB]

/-- The difference of the truncations at two levels, as the product of `x` with a difference of
indicators. -/
theorem truncate_sub_truncate (c d x : ℝ) : truncate c x - truncate d x =
    x * ((Icc (-c) c).indicator 1 x - (Icc (-d) d).indicator 1 x) := by
  simp only [truncate_def, indicator_apply, id_eq, Pi.one_apply]
  split_ifs <;> ring

/-- Truncation at a nonnegative level bounds the absolute value by that level. -/
@[simp]
theorem abs_truncate_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |truncate c x| ≤ c := by
  rw [← norm_eq_abs, truncate_def, norm_indicator_eq_indicator_norm]
  exact indicator_apply_le' (fun hx ↦ by simpa [abs_le] using hx) fun _ ↦ hc

/-- Truncation does not increase the absolute value. -/
theorem abs_truncate_le_abs (c x : ℝ) : |truncate c x| ≤ |x| := by
  simpa only [norm_eq_abs, truncate_def, id_eq] using
    norm_indicator_le_norm_self (s := Icc (-c) c) id x

/-- Truncation is a measurable function of the observation. -/
@[fun_prop]
theorem measurable_truncate (c : ℝ) : Measurable (truncate c) :=
  measurable_id.indicator measurableSet_Icc

/-- Truncation is continuous away from the boundary `|x| = c`. -/
@[fun_prop]
theorem continuousAt_truncate {c x : ℝ} (hx : |x| ≠ c) : ContinuousAt (truncate c) x := by
  have hIcc : Icc (-c) c = {y : ℝ | |y| ≤ c} := by ext; simp [abs_le]
  rw [truncate_def, hIcc]
  apply continuous_id.continuousOn.continuousAt_indicator
  exact fun h ↦ hx (frontier_le_subset_eq continuous_abs continuous_const h)

/-- The continuous truncation `max (-1) (min x 1)` agrees with `truncate 1` on `[-1, 1]` and has
modulus `1` outside, so the two differ by at most `min 1 (x ^ 2)`. -/
theorem abs_max_neg_min_sub_truncate_one_le (x : ℝ) :
    |max (-1) (min x 1) - truncate 1 x| ≤ min 1 (x ^ 2) := by
  rcases le_or_gt |x| 1 with hx | hx
  · rw [truncate_of_abs_le hx, min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1,
      sub_self, abs_zero]
    positivity
  · have h1 : min 1 (x ^ 2) = 1 := min_eq_left (by nlinarith [sq_abs x, abs_nonneg x])
    rw [truncate_of_lt_abs hx, sub_zero, h1]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The truncation `truncate 1 x` differs from `sin x` by at most `min 1 (x ^ 2)`. -/
theorem abs_truncate_one_sub_sin_le (x : ℝ) : |truncate 1 x - sin x| ≤ min 1 (x ^ 2) := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
    have h2 := mul_le_mul_of_nonneg_left hx (sq_nonneg |x|)
    rw [truncate_of_abs_le hx, min_eq_right h1]
    nlinarith [abs_sub_sin_le x, sq_abs x, sq_nonneg x]
  · have h1 : 1 ≤ x ^ 2 := ((one_lt_sq_iff_one_lt_abs x).2 hx).le
    rw [truncate_of_lt_abs hx, min_eq_left h1, zero_sub, abs_neg]
    exact abs_sin_le_one x

end Real
