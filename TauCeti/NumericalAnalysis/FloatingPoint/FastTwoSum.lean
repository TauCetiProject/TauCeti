/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.SumError

/-!
# Fast2Sum in binary and ternary arithmetic

Fast2Sum recovers the rounding error of an addition in two further operations when
the first summand has the larger exponent (or the exponents agree), and more generally when the
first summand is an integer multiple of the quantum of the second. This allows
compensated summation to retain the low part of a sum.

The only possible obstruction is an inexact subtraction of the first summand from
the rounded sum. The exponent constraints on the sum reduce this to a first summand whose exponent
is at most that of the second, with room for a carry. In radix two or three, every integer lies
within one unit of a multiple of the radix. Thus rounding changes the sum by at most
one quantum of the second summand, and the reconstructed summand still fits, possibly as a radix
power.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., 2018,
  Theorem 4.3 and Algorithm 4.3, pp. 104–107.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), Algorithm 3.3 and Theorem 3.4, p. 305 (binary64).
-/

public section

namespace TauCeti

/-- Fast2Sum returns a rounded sum and a correction computed by two subtractions. -/
def fastTwoSum (rnd : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnd (a + b)
  (s, rnd (b - rnd (s - a)))

/-- The leading term of Fast2Sum. -/
@[simp] theorem fastTwoSum_fst (rnd : ℝ → ℝ) (a b : ℝ) :
    (fastTwoSum rnd a b).1 = rnd (a + b) := (rfl)

/-- The correction term of Fast2Sum. -/
@[simp] theorem fastTwoSum_snd (rnd : ℝ → ℝ) (a b : ℝ) :
    (fastTwoSum rnd a b).2 = rnd (b - rnd (rnd (a + b) - a)) := (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ} {a b : ℝ}

namespace IsRoundToNearest

-- A candidate at the next exponent, given in units of the input quantum.
private theorem exists_near_sum (hβ : F.radix ≤ 3) {m n : ℤ}
    (hm : |m| < (F.radix : ℤ) ^ F.precision) (hn : |n| < (F.radix : ℤ) ^ F.precision) :
    ∃ k : ℤ, |k| < (F.radix : ℤ) ^ F.precision ∧ |k * F.radix - (m + n)| ≤ 1 := by
  refine ⟨(m + n + 1) / F.radix, ?_⟩
  rw [abs_lt] at hm hn
  rw [abs_lt, abs_le]
  have h := F.two_le_radix
  rcases (by omega : F.radix = 2 ∨ F.radix = 3) with h | h <;>
    simp only [h, Nat.cast_ofNat] at * <;> omega

private theorem abs_round_add_sub_le_value_one (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    {e : ℤ} (hlo : F.emin ≤ e) (hhi : e < F.emax) (ha : a ∈ AddSubgroup.zmultiples (F.value 1 e))
    (hb : b ∈ AddSubgroup.zmultiples (F.value 1 e)) (halt : |a| < (F.radix : ℝ) ^ (e + 1))
    (hblt : |b| < (F.radix : ℝ) ^ (e + 1)) : |rnd (a + b) - (a + b)| ≤ F.value 1 e := by
  obtain ⟨m, rfl⟩ := mem_zmultiples_value_one_iff.1 ha
  obtain ⟨n, rfl⟩ := mem_zmultiples_value_one_iff.1 hb
  rw [abs_value, ← value_radix_pow_precision, value_lt_value] at halt hblt
  obtain ⟨k, hk, hdiff⟩ := exists_near_sum hβ halt hblt
  have hv : F.Valid k (e + 1) := F.valid_iff.mpr ⟨hk, by omega, by omega⟩
  refine (h.abs_sub_le _ (F.value_mem_numbers hv)).trans ?_
  have hval := F.value_mul_radix_pow k e 1
  rw [pow_one, Nat.cast_one] at hval
  have hid : F.value k (e + 1) - (F.value m e + F.value n e) =
      F.value (k * F.radix - (m + n)) e := by
    rw [← hval]
    simp only [value_def, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  rwa [hid, abs_value, value_le_value]

-- At the limiting significand the difference is a radix power, in the next binade.
private theorem sub_mem_of_abs_sub_le_value_one {s : ℝ} {e : ℤ} (hlo : F.emin ≤ e)
    (hhi : e < F.emax) (hsa : s - a ∈ AddSubgroup.zmultiples (F.value 1 e))
    (hb : b ∈ AddSubgroup.zmultiples (F.value 1 e)) (hblt : |b| < (F.radix : ℝ) ^ (e + 1))
    (herr : |s - (a + b)| ≤ F.value 1 e) : s - a ∈ F.numbers := by
  have hle : |s - a| ≤ (F.radix : ℝ) ^ (e + 1) := by
    have := abs_add_le (s - (a + b)) b
    rw [← sub_sub, sub_add_cancel] at this
    rw [← sub_sub] at herr
    linarith [abs_add_value_one_le_of_mem_zmultiples hb hblt]
  rcases hle.lt_or_eq with hlt | heq
  · exact mem_numbers_of_mem_zmultiples_value_one hlo hhi.le hsa hlt
  · rw [← F.abs_mem_numbers_iff, heq]
    exact F.radix_zpow_mem_numbers_of_spacing_exponent_le (by omega) (by omega)

/-- In radix two or three, the first subtraction in Fast2Sum is exact for representable
inputs `a` and `b` when `b = 0` or `a` is an integer multiple of the quantum of `b`, however small
`|a|` is compared with `|b|`. This holds even when the rounded sum saturates at a finite
endpoint. -/
theorem round_add_sub_mem_numbers_of_eq_mul_quantum (h : F.IsRoundToNearest rnd)
    (hβ : F.radix ≤ 3) (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (hab : b ≠ 0 → ∃ m : ℤ, a = m * F.quantum b) : rnd (a + b) - a ∈ F.numbers := by
  obtain rfl | hb0 := eq_or_ne b 0
  · simp [h.eq_of_mem ha]
  obtain ⟨m, hm⟩ := hab hb0
  have hlo := F.emin_le_exponent b
  have hhi := exponent_le_emax_of_abs_le_maxFinite hb0 (F.abs_le_maxFinite hb)
  have hblt := F.abs_lt_radix_zpow_exponent_add_one b
  -- `a`, `b` and the difference are multiples of the quantum of `b`
  have hag : a ∈ AddSubgroup.zmultiples (F.value 1 (F.exponent b)) :=
    mem_zmultiples_value_one_iff.2 ⟨m, (F.value_exponent m b).trans hm.symm⟩
  have hbg := mem_zmultiples_value_one_of_le_exponent hb fun _ ↦ le_rfl
  have hdg := sub_mem (h.round_mem_zmultiples_value_one hhi (add_mem hag hbg)) hag
  rcases le_total F.maxFinite |a + b| with hΩ | hΩ
  · refine mem_numbers_of_mem_zmultiples_value_one hlo hhi hdg (lt_of_le_of_lt ?_ hblt)
    rw [add_comm a b] at hΩ ⊢
    exact h.abs_round_add_sub_le_of_maxFinite_le ha hΩ
  by_contra hne
  have hle := (h.exponents_of_round_add_sub_not_mem_numbers hb ha (by rwa [add_comm b a])).1
  have hmax : F.exponent b < F.emax := by
    refine hhi.lt_of_ne fun he ↦ hne ?_
    have hlt : |a + b| < (F.radix : ℝ) ^ (F.exponent b + 1) := by
      rw [he]
      exact hΩ.trans_lt maxFinite_lt_radix_zpow_emax_add_one
    rwa [h.eq_of_mem (mem_numbers_of_mem_zmultiples_value_one hlo hhi (add_mem hag hbg) hlt),
      add_sub_cancel_left]
  have halt := (F.abs_lt_radix_zpow_exponent_add_one a).trans_le
    (zpow_le_zpow_right₀ F.one_le_radix (add_le_add_left hle 1))
  exact hne (sub_mem_of_abs_sub_le_value_one hlo hmax hdg hbg hblt
    (h.abs_round_add_sub_le_value_one hβ hlo hmax hag hbg halt hblt))

-- The exponent condition makes the first summand a multiple of the quantum of the second.
private theorem exists_eq_mul_quantum (ha : a ∈ F.numbers)
    (he : a = 0 ∨ b = 0 ∨ F.exponent b ≤ F.exponent a) (hb0 : b ≠ 0) :
    ∃ m : ℤ, a = m * F.quantum b := by
  rcases he with rfl | he | he
  · exact ⟨0, by simp⟩
  · exact absurd he hb0
  · exact exists_int_mul_quantum ha he

/-- In radix two or three, the first subtraction in Fast2Sum is exact for representable
inputs `a` and `b` when `a = 0`, `b = 0` or `F.exponent b ≤ F.exponent a`. This holds even
when the rounded sum saturates at a finite endpoint. -/
theorem round_add_sub_mem_numbers (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (he : a = 0 ∨ b = 0 ∨ F.exponent b ≤ F.exponent a) : rnd (a + b) - a ∈ F.numbers :=
  h.round_add_sub_mem_numbers_of_eq_mul_quantum hβ ha hb (exists_eq_mul_quantum ha he)

end IsRoundToNearest

/-- Under rounding to nearest, in every radix, the correction term of Fast2Sum is the rounding
error of the sum of representable inputs `a` and `b` as soon as its first subtraction
`rnd (a + b) - a` is exact: the second subtraction then computes that error, which is a number. -/
theorem fastTwoSum_snd_of_sub_mem_numbers (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hsub : rnd (a + b) - a ∈ F.numbers) :
    (fastTwoSum rnd a b).2 = a + b - rnd (a + b) := by
  have hres : b - (rnd (a + b) - a) = a + b - rnd (a + b) := by abel
  rw [fastTwoSum_snd, h.eq_of_mem hsub, hres, h.eq_of_mem (h.add_sub_mem_numbers ha hb)]

/-- Under rounding to nearest, in every radix, **Fast2Sum** recovers the exact sum of
representable inputs `a` and `b` as soon as its first subtraction `rnd (a + b) - a` is exact. -/
theorem fastTwoSum_add_of_sub_mem_numbers (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hsub : rnd (a + b) - a ∈ F.numbers) :
    (fastTwoSum rnd a b).1 + (fastTwoSum rnd a b).2 = a + b := by
  rw [fastTwoSum_fst, fastTwoSum_snd_of_sub_mem_numbers h ha hb hsub]
  abel

/-- In radix two or three, **Fast2Sum** recovers the exact sum of representable inputs `a` and `b`
when `b = 0` or `a` is an integer multiple of the quantum of `b`, however small `|a|` is compared
with `|b|`. -/
theorem fastTwoSum_add_of_eq_mul_quantum (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hab : b ≠ 0 → ∃ m : ℤ, a = m * F.quantum b) :
    (fastTwoSum rnd a b).1 + (fastTwoSum rnd a b).2 = a + b :=
  fastTwoSum_add_of_sub_mem_numbers h ha hb
    (h.round_add_sub_mem_numbers_of_eq_mul_quantum hβ ha hb hab)

/-- In radix two or three, **Fast2Sum** recovers the exact sum of representable inputs
`a` and `b` when `a = 0`, `b = 0` or `F.exponent b ≤ F.exponent a`. Rounding to nearest may
break ties arbitrarily and saturates at the endpoints outside the finite range. -/
theorem fastTwoSum_add (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (he : a = 0 ∨ b = 0 ∨ F.exponent b ≤ F.exponent a) :
    (fastTwoSum rnd a b).1 + (fastTwoSum rnd a b).2 = a + b :=
  fastTwoSum_add_of_eq_mul_quantum h hβ ha hb (IsRoundToNearest.exists_eq_mul_quantum ha he)

end FloatingPointFormat

end TauCeti
