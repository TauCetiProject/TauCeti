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

private theorem abs_round_add_sub_le_quantum (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    {m n : ℤ} (hm : a = m * F.quantum b) (hn : b = n * F.quantum b)
    (hmb : |m| < (F.radix : ℤ) ^ F.precision) (hnb : |n| < (F.radix : ℤ) ^ F.precision)
    (hemax : F.exponent b < F.emax) :
    |rnd (a + b) - (a + b)| ≤ F.quantum b := by
  obtain ⟨k, hk, hdiff⟩ := exists_near_sum hβ hmb hnb
  have hv : F.Valid k (F.exponent b + 1) :=
    F.valid_iff.mpr ⟨hk, by have := F.emin_le_exponent b; omega, by omega⟩
  refine (h.abs_sub_le _ (F.value_mem_numbers hv)).trans ?_
  have hval := F.value_mul_radix_pow k (F.exponent b) 1
  rw [pow_one, Nat.cast_one] at hval
  have hid : F.value k (F.exponent b + 1) - (a + b) =
      ((k * F.radix - (m + n) : ℤ) : ℝ) * F.quantum b := by
    rw [← hval, value_exponent, Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hm, ← hn]
  rw [hid, abs_mul, abs_of_pos (F.quantum_pos b)]
  exact mul_le_of_le_one_left (F.quantum_pos b).le (by exact_mod_cast hdiff)

-- At the limiting significand the difference carries into the next binade.
private theorem sub_mem_of_abs_sub_le_quantum {s : ℝ} {m n k : ℤ} (hm : a = m * F.quantum b)
    (hn : b = n * F.quantum b) (hk : s = k * F.quantum b)
    (hnb : |n| < (F.radix : ℤ) ^ F.precision) (hemax : F.exponent b < F.emax)
    (herr : |s - (a + b)| ≤ F.quantum b) : s - a ∈ F.numbers := by
  let d := k - m
  have hd : (d : ℝ) * F.quantum b = s - a := by
    dsimp only [d]
    rw [Int.cast_sub, sub_mul, ← hk, ← hm]
  have hdiff : |d - n| ≤ 1 := by
    have hmul : |((d - n : ℤ) : ℝ) * F.quantum b| ≤ F.quantum b := by
      rw [Int.cast_sub, sub_mul, hd, ← hn, sub_sub]
      exact herr
    rw [abs_mul, abs_of_pos (F.quantum_pos b)] at hmul
    exact_mod_cast (mul_le_mul_iff_left₀ (F.quantum_pos b)).mp
      (hmul.trans_eq (one_mul _).symm)
  have hdle : |d| ≤ (F.radix : ℤ) ^ F.precision := by
    rw [abs_lt] at hnb
    rw [abs_le] at hdiff ⊢
    omega
  rw [← hd]
  refine (intCast_mul_quantum_mem_numbers_or_maxFinite_lt hemax.le hdle).resolve_right
    (not_lt.mpr ?_)
  rw [← value_exponent, abs_value]
  refine le_trans ?_ ((le_abs_self _).trans
    (F.abs_value_le_maxFinite (F.valid_iff.mp F.valid_maxFinite).1
      (Int.add_one_le_iff.mpr hemax)))
  have hval := F.value_mul_radix_pow ((F.radix : ℤ) ^ F.precision - 1) (F.exponent b) 1
  rw [pow_one, Nat.cast_one] at hval
  rw [← hval, value_le_value]
  have := F.one_lt_significand_bound
  nlinarith [show (2 : ℤ) ≤ F.radix by exact_mod_cast F.two_le_radix]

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
  have hn := (F.integralSignificand_mul_quantum hb).symm
  obtain ⟨hnb, hlo, hhi⟩ := F.valid_iff.mp (F.valid_integralSignificand hb hb0)
  set n := F.integralSignificand b
  have hsum : a + b = F.value (m + n) (F.exponent b) := by
    rw [value_exponent, Int.cast_add, add_mul, ← hm, ← hn]
  obtain ⟨k, hk⟩ := mem_zmultiples_value_one_iff.1
    (h.round_mem_zmultiples_value_one hhi (mem_zmultiples_value_one_iff.2 ⟨m + n, hsum.symm⟩))
  rw [value_exponent, eq_comm] at hk
  rcases le_total F.maxFinite |a + b| with hΩ | hΩ
  · have hle : |rnd (a + b) - a| ≤ |F.value n (F.exponent b)| := by
      rw [F.value_integralSignificand hb, add_comm a b]
      exact h.abs_round_add_sub_le_of_maxFinite_le ha (by rwa [add_comm b a])
    have hd : rnd (a + b) - a = F.value (k - m) (F.exponent b) := by
      rw [value_exponent, Int.cast_sub, sub_mul, ← hk, ← hm]
    rw [hd, abs_value, abs_value, value_le_value] at hle
    exact hd ▸ F.value_mem_numbers (F.valid_iff.mpr ⟨hle.trans_lt hnb, hlo, hhi⟩)
  by_contra hne
  have hle := (h.exponents_of_round_add_sub_not_mem_numbers hb ha (by rwa [add_comm b a])).1
  have hsum_mem : a + b ∉ F.numbers := fun hs ↦
    hne (by rwa [h.eq_of_mem hs, add_sub_cancel_left])
  have hmax : F.exponent b < F.emax := by
    refine hhi.lt_of_ne fun he ↦ hsum_mem ?_
    rw [hsum, he, maxFinite_def, abs_value, value_le_value] at hΩ
    exact hsum ▸ F.value_mem_numbers (F.valid_iff.mpr ⟨by omega, hlo, hhi⟩)
  have hmb : |m| < (F.radix : ℤ) ^ F.precision := by
    have hq : F.quantum a ≤ F.quantum b := by
      rw [quantum_def, quantum_def]
      exact zpow_le_zpow_right₀ F.one_le_radix (by omega)
    have hlt := (F.abs_lt_radix_pow_mul_quantum a).trans_le
      (mul_le_mul_of_nonneg_left hq (pow_pos F.radix_pos _).le)
    rw [hm, abs_mul, abs_of_pos (F.quantum_pos b)] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right hlt (F.quantum_pos b).le
  exact hne (sub_mem_of_abs_sub_le_quantum hm hn hk hnb hmax
    (h.abs_round_add_sub_le_quantum hβ hm hn hmb hnb hmax))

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
