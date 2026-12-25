/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Field

/-!
# Squared deviations from a finite mean

The sum of squared deviations splits into the sum at the mean and the squared excess, over any
field of characteristic zero. Over `ℝ` the mean therefore minimizes the sum of squared deviations,
and on a nonempty set only the mean does. Each squared deviation is bounded by the total
`∑ yⱼ ^ 2 - (∑ yⱼ) ^ 2 / card s` (`Finset.sq_sub_mean_le`). For weights with nonzero sum, over any
field, `Finset.sum_mul_sub_sq_eq_of_sum_ne_zero` completes the square around the weighted mean. For
nonnegative weights in a linearly ordered field the remaining term is nonnegative
(`Finset.sum_mul_sq_sub_sq_sum_mul_div_nonneg`). Both are specialized to points `t i` of weight one
and one further point `m` of weight `w`.
-/

public section

namespace Finset

/-- The sum of squared deviations from `c` equals the sum at the mean plus the excess, over any
field of characteristic zero. This also holds for the empty set, where the mean is defined as
zero. -/
theorem sum_sq_sub_mean {ι R : Type*} [Field R] [CharZero R] (s : Finset ι) (t : ι → R) (c : R) :
    (∑ i ∈ s, (t i - c) ^ 2) =
      (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) +
        s.card * (c - (∑ j ∈ s, t j) / s.card) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (s.card : R) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hs)
  -- The weighted identity with the uniform weights `1 / card s`, scaled by `card s`.
  have h := sum_mul_sub_sq_eq s (w := fun _ ↦ (s.card : R)⁻¹) (by simp [hcard]) c t
  simp only [← mul_sum, ← div_eq_inv_mul (∑ i ∈ s, t i)] at h
  have hflip (a : R) : ∑ i ∈ s, (a - t i) ^ 2 = ∑ i ∈ s, (t i - a) ^ 2 :=
    sum_congr rfl fun i _ ↦ by ring
  rw [hflip, hflip] at h
  have hscaled := congrArg ((s.card : R) * ·) h
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at hscaled
  rw [hscaled, add_comm]

/-- **Completing the square with arbitrary weights.** If the weights `w i`, `i ∈ s`, have nonzero
sum, the weighted squared deviations of the points `t i` from `c` add up to the total weight times
the squared deviation of `c` from the weighted mean, plus a term free of `c`. -/
theorem sum_mul_sub_sq_eq_of_sum_ne_zero {ι R : Type*} [Field R] (s : Finset ι) {w : ι → R}
    (hw : ∑ i ∈ s, w i ≠ 0) (t : ι → R) (c : R) :
    ∑ i ∈ s, w i * (t i - c) ^ 2 =
      (∑ i ∈ s, w i) * (c - (∑ i ∈ s, w i * t i) / ∑ i ∈ s, w i) ^ 2 +
        (∑ i ∈ s, w i * t i ^ 2 - (∑ i ∈ s, w i * t i) ^ 2 / ∑ i ∈ s, w i) := by
  have h : ∑ i ∈ s, w i * (t i - c) ^ 2 =
      ∑ i ∈ s, w i * t i ^ 2 - 2 * c * ∑ i ∈ s, w i * t i + (∑ i ∈ s, w i) * c ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h]
  field_simp
  ring

/-- For nonnegative weights the term free of `c` in `Finset.sum_mul_sub_sq_eq_of_sum_ne_zero` is
nonnegative, over any linearly ordered field. If the weights sum to zero, the quotient is zero by
convention. -/
theorem sum_mul_sq_sub_sq_sum_mul_div_nonneg {ι R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {w : ι → R} (hw : ∀ i ∈ s, 0 ≤ w i) (t : ι → R) :
    0 ≤ ∑ i ∈ s, w i * t i ^ 2 - (∑ i ∈ s, w i * t i) ^ 2 / ∑ i ∈ s, w i := by
  have hterm (i : ι) : w i * t i ^ 2 = (w i * t i) ^ 2 / w i := by
    rw [mul_pow, sq (w i), mul_div_right_comm, mul_self_div_self]
  simp only [hterm]
  rw [sum_sq_div_sub_sq_sum_div s fun i _ hi ↦ by rw [hi, zero_mul]]
  exact sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hw i hi)

/-- **Completing the square with a weighted point.** If `w + card s ≠ 0`, the squared deviations
from `c` of the points `t i`, `i ∈ s`, and of a point `m` of weight `w` add up to `w + card s` times
the squared deviation of `c` from the weighted mean, plus a term free of `c`. -/
theorem mul_sub_sq_add_sum_sub_sq {ι R : Type*} [Field R] (s : Finset ι) (t : ι → R) {w : R}
    (hw : w + s.card ≠ 0) (m c : R) :
    w * (c - m) ^ 2 + ∑ i ∈ s, (t i - c) ^ 2 =
      (w + s.card) * (c - (w * m + ∑ i ∈ s, t i) / (w + s.card)) ^ 2 +
        ((∑ i ∈ s, t i ^ 2) + w * m ^ 2 - (w * m + ∑ i ∈ s, t i) ^ 2 / (w + s.card)) := by
  rw [sub_sq_comm c m, add_comm (∑ i ∈ s, t i ^ 2)]
  simpa using sum_mul_sub_sq_eq_of_sum_ne_zero (insertNone s) (w := fun o ↦ o.elim w 1)
    (by simpa using hw) (fun o ↦ o.elim m t) c

/-- In characteristic zero and for `w + n ≠ 0`, the term free of `c` in
`Finset.mul_sub_sq_add_sum_sub_sq` is the sum of the squared deviations of the `n` points from their
mean, plus `w n / (w + n)` times the squared distance from that mean to `m`. This also holds for
`n = 0`, where the mean is defined as zero. -/
theorem sum_sq_add_mul_sq_sub_div {ι R : Type*} [Field R] [CharZero R] (s : Finset ι) (t : ι → R)
    {w : R} (hw : w + s.card ≠ 0) (m : R) :
    (∑ i ∈ s, t i ^ 2) + w * m ^ 2 - (w * m + ∑ i ∈ s, t i) ^ 2 / (w + s.card) =
      (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) +
        w * s.card * ((∑ i ∈ s, t i) / s.card - m) ^ 2 / (w + s.card) := by
  have hmean : ∑ i ∈ s, t i = s.card * ((∑ i ∈ s, t i) / s.card) :=
    (mul_div_cancel_of_imp' fun h ↦ by
      rw [card_eq_zero.1 (Nat.cast_eq_zero.1 h), sum_empty]).symm
  have h := mul_sub_sq_add_sum_sub_sq s t hw m m
  rw [sum_sq_sub_mean] at h
  generalize (∑ i ∈ s, t i) / (s.card : R) = b at h hmean ⊢
  rw [hmean] at h ⊢
  rw [← sub_eq_iff_eq_add'.2 h]
  field_simp
  ring

/-- For a weight `0 ≤ w` the term free of `c` in `Finset.mul_sub_sq_add_sum_sub_sq` is nonnegative,
over any linearly ordered field. This includes the empty set with `w = 0`, where the quotient is
zero by convention. -/
theorem sum_sq_add_mul_sq_sub_div_nonneg {ι R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (t : ι → R) {w : R} (hw : 0 ≤ w) (m : R) :
    0 ≤ (∑ i ∈ s, t i ^ 2) + w * m ^ 2 - (w * m + ∑ i ∈ s, t i) ^ 2 / (w + s.card) := by
  rw [add_comm (∑ i ∈ s, t i ^ 2)]
  simpa using sum_mul_sq_sub_sq_sum_mul_div_nonneg (insertNone s) (w := fun o ↦ o.elim w 1)
    (forall_mem_insertNone.2 ⟨hw, fun _ _ ↦ zero_le_one⟩) fun o ↦ o.elim m t

/-- The mean minimizes the sum of squared deviations, even for an empty set. -/
theorem sum_sq_sub_mean_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ≤
      ∑ i ∈ s, (t i - c) ^ 2 := by
  calc
    (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ≤
        (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) +
          s.card * (c - (∑ j ∈ s, t j) / s.card) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = ∑ i ∈ s, (t i - c) ^ 2 := (sum_sq_sub_mean s t c).symm

/-- One squared deviation from the mean is at most the total squared deviation of a finite
family over a linearly ordered field. -/
theorem sq_sub_mean_le {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (y : ι → R) {i : ι} (hi : i ∈ s) :
    (y i - (∑ j ∈ s, y j) / s.card) ^ 2 ≤
      ∑ j ∈ s, y j ^ 2 - (∑ j ∈ s, y j) ^ 2 / s.card := by
  have hsum := sum_sq_div_sub_sq_sum_div s (a := y) (b := fun _ ↦ (1 : R)) (by simp)
  simp only [div_one, sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [hsum]
  exact single_le_sum (fun j _ ↦ sq_nonneg (y j - (∑ k ∈ s, y k) / s.card)) hi

/-- On a nonempty set, equality with the minimum holds only at the mean. -/
theorem sum_sq_sub_mean_eq_iff {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (hs : s.Nonempty) (c : ℝ) :
    (∑ i ∈ s, (t i - c) ^ 2) =
        (∑ i ∈ s, (t i - (∑ j ∈ s, t j) / s.card) ^ 2) ↔
      c = (∑ j ∈ s, t j) / s.card := by
  rw [sum_sq_sub_mean, add_eq_left]
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_ne_zero.mpr hs)
  rw [mul_eq_zero, or_iff_right hcard, sq_eq_zero_iff, sub_eq_zero]

end Finset
