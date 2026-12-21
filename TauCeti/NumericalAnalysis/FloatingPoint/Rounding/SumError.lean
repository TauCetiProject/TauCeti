/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Sterbenz

/-!
# The error of a rounded sum

For two numbers of a format, the residual `a + b - rnd (a + b)` of rounding to nearest
is itself a number. This makes it possible to recover the error in a second floating-point
word. The result allows gradual underflow and arbitrary tie breaking. It even holds beyond
the finite range for the nearest-point convention, which saturates at the endpoints.

The key is to compare exponents. An inexact sum must move to a higher exponent than the
smaller operand exponent, unless rounding saturates. A nonzero residual is no larger in
magnitude than either operand, so all three terms are integer multiples of its quantum.

If subtracting a summand from the rounded sum is inexact,
`IsRoundToNearest.exponents_of_round_add_sub_not_mem_numbers` bounds its exponent
relative to the other summand and both rounded outputs. Whether exact or not, rounding the
difference `a - rnd (a + b)` costs at most the rounding error of the sum when `b` is a number
(`IsRoundToNearest.abs_round_sub_round_add_sub_le`), which bounds the correction computed by
Kahan's compensated summation.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., 2018,
  §4.3, pp. 103–107.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), (3.1), p. 304.
-/

public section

namespace TauCeti.FloatingPointFormat

variable {F : FloatingPointFormat} {a b : ℝ}

/-- A sum outside the format has exponent strictly above the smaller input exponent. -/
theorem min_exponent_lt_of_add_not_mem_numbers (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (hs : a + b ∉ F.numbers) :
    min (F.exponent a) (F.exponent b) < F.exponent (a + b) := by
  by_contra! he
  apply hs
  rw [← sub_neg_eq_add]
  exact sub_mem_numbers_of_exponent_le ha (F.neg_mem_numbers_iff.2 hb) (by simpa using he)

namespace IsRoundToNearest

variable {rnd : ℝ → ℝ}

/-- The rounding error of a sum is bounded by the magnitude of either summand. -/
theorem abs_sub_add_le_min (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) : |rnd (a + b) - (a + b)| ≤ min |a| |b| := by
  apply le_min
  · simpa only [abs_sub_comm b, add_sub_cancel_right] using h.abs_sub_le (a + b) hb
  · simpa only [abs_sub_comm a, add_sub_cancel_left] using h.abs_sub_le (a + b) ha

/-- Subtracting a rounded sum `rnd (a + b)` from its first summand and rounding again costs
at most the rounding error of the sum, when the second summand `b` is a number: `-b` is a
candidate at that distance. The first summand `a` may be any real. -/
theorem abs_round_sub_round_add_sub_le (h : F.IsRoundToNearest rnd) (a : ℝ)
    (hb : b ∈ F.numbers) :
    |rnd (a - rnd (a + b)) - (a - rnd (a + b))| ≤ |rnd (a + b) - (a + b)| := by
  have hd := h.abs_sub_le (a - rnd (a + b)) (F.neg_mem_numbers_iff.2 hb)
  rwa [show -b - (a - rnd (a + b)) = rnd (a + b) - (a + b) by ring] at hd

/-- Adding the second summand back to the rounded difference `rnd (a - rnd (a + b))` leaves at
most twice the rounding error of the sum, when `b` is a number. -/
theorem abs_round_sub_round_add_add_le (h : F.IsRoundToNearest rnd) (a : ℝ)
    (hb : b ∈ F.numbers) :
    |rnd (a - rnd (a + b)) + b| ≤ 2 * |rnd (a + b) - (a + b)| := by
  have hd := h.abs_round_sub_round_add_sub_le a hb
  have hid : rnd (a - rnd (a + b)) + b =
      (rnd (a - rnd (a + b)) - (a - rnd (a + b))) - (rnd (a + b) - (a + b)) := by ring
  rw [hid, two_mul]
  exact (abs_sub _ _).trans (add_le_add hd le_rfl)

/-- **The error of a rounded sum is representable.** Any tie rule is allowed. Outside the
finite range this uses saturation, as specified by `IsRoundToNearest`. -/
theorem add_sub_mem_numbers (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) : a + b - rnd (a + b) ∈ F.numbers := by
  by_cases hs : a + b ∈ F.numbers
  · rw [h.eq_of_mem hs, sub_self]
    exact F.zero_mem_numbers
  set e := a + b - rnd (a + b) with he
  have he0 : e ≠ 0 := fun hz ↦ hs ((sub_eq_zero.mp hz).symm ▸ h.mem_numbers _)
  have herr := h.abs_sub_add_le_min ha hb
  rw [abs_sub_comm, ← he] at herr
  obtain ⟨hea, heb⟩ := le_min_iff.mp herr
  have heΩ := exponent_le_emax_of_abs_le_maxFinite he0 (hea.trans (F.abs_le_maxFinite ha))
  have hlt := min_exponent_lt_of_add_not_mem_numbers ha hb hs
  have ea := exponent_mono (F := F) he0 hea
  have eb := exponent_mono (F := F) he0 heb
  have es := (le_min ((le_min ea eb).trans hlt.le) heΩ).trans (h.min_exponent_emax_le _)
  obtain ⟨m, hm⟩ := exists_int_mul_quantum ha ea
  obtain ⟨n, hn⟩ := exists_int_mul_quantum hb eb
  obtain ⟨k, hk⟩ := exists_int_mul_quantum (h.mem_numbers _) es
  refine (mem_numbers_iff_exists_int_mul_quantum heΩ).2 ⟨m + n - k, ?_⟩
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hm, ← hn, ← hk, he]

-- When the sum saturates, subtracting b from the endpoint leaves at most |a|.
private theorem abs_sub_le_of_maxFinite_le (h : F.IsRoundToNearest rnd) (hb : b ∈ F.numbers)
    (hΩ : F.maxFinite ≤ |a + b|) : |rnd (a + b) - b| ≤ |a| := by
  rcases le_abs.mp hΩ with hp | hn
  · rw [h.eq_maxFinite_of_le hp, abs_of_nonneg (sub_nonneg.mpr (F.isGreatest_numbers.2 hb))]
    linarith [le_abs_self a]
  · rw [h.eq_neg_maxFinite_of_le (le_neg.mp hn),
      abs_of_nonpos (sub_nonpos.mpr (F.isLeast_numbers.2 hb))]
    linarith [neg_le_abs a]

/-- If subtracting the second summand from the rounded sum is inexact, its exponent
was at most that of the first summand and strictly below both output exponents.
Equal input exponents also rule out overflow of the sum. -/
theorem exponents_of_round_add_sub_not_mem_numbers (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hne : rnd (a + b) - b ∉ F.numbers) :
    F.exponent b ≤ F.exponent a ∧ F.exponent b < F.exponent (rnd (a + b)) ∧
      F.exponent b < F.exponent (rnd (rnd (a + b) - b)) ∧
      (F.exponent a = F.exponent b → |a + b| ≤ F.maxFinite) := by
  have hs : a + b ∉ F.numbers := by
    intro hab
    rw [h.eq_of_mem hab, add_sub_cancel_right] at hne
    exact hne ha
  have hs0 : a + b ≠ 0 := fun hz ↦ hs (hz ▸ F.zero_mem_numbers)
  have hd0 : rnd (a + b) - b ≠ 0 := fun hz ↦ hne (hz ▸ F.zero_mem_numbers)
  have es := min_exponent_lt_of_add_not_mem_numbers ha hb hs
  have ed : min (F.exponent (rnd (a + b))) (F.exponent b) <
      F.exponent (rnd (a + b) - b) := by
    simpa only [exponent_neg, ← sub_eq_add_neg] using
      min_exponent_lt_of_add_not_mem_numbers (h.mem_numbers (a + b))
        (F.neg_mem_numbers_iff.2 hb) (by rwa [← sub_eq_add_neg])
  have ers := h.min_exponent_emax_le (a + b)
  have erd := h.min_exponent_emax_le (rnd (a + b) - b)
  have hd : |rnd (a + b) - b| ≤ 2 * |a| := by
    simpa only [abs_sub_comm b, add_sub_cancel_right] using h.abs_sub_le_two_mul hb (a + b)
  -- If a had smaller exponent than b, the two inexact operations would force
  -- two exponent increases, but the distance bound permits at most one.
  have eda := exponent_le_add_one_of_abs_le_two_mul (F := F) hd0 hd
  rcases le_total |a + b| F.maxFinite with hΩ | hΩ
  · have := exponent_le_emax_of_abs_le_maxFinite hs0 hΩ
    refine ⟨?_, ?_, ?_, fun _ ↦ hΩ⟩ <;> omega
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact hs (by simpa)
    have ea := exponent_le_emax_of_abs_le_maxFinite ha0 (F.abs_le_maxFinite ha)
    have := exponent_mono (F := F) hd0 (h.abs_sub_le_of_maxFinite_le hb hΩ)
    refine ⟨?_, ?_, ?_, fun he ↦ False.elim ?_⟩ <;> omega

end IsRoundToNearest

end TauCeti.FloatingPointFormat
