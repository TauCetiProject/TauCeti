/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial coefficients and inverse factorials

The factorial quotient formula for a binomial coefficient gives identities between products of
inverse factorials in a characteristic-zero division semiring. These are the scalar identities
used in the multiplication and binomial formulas for divided powers, as well as the sum of
complementary inverse factorial products `∑_{i ≤ n} (i!)⁻¹ ((n - i)!)⁻¹ = (n!)⁻¹ * 2 ^ n`.

In any ring, `Nat.cast_choose_mul_sub` casts the recurrence `Nat.choose_succ_right_eq` with the
subtraction `n - k` taken in the ring.

In a characteristic-zero division semiring, `Nat.cast_choose_add_one_div_cast_choose` and
`Nat.cast_choose_add_two_div_cast_choose` give the ratios of binomial coefficients obtained by
raising both indices by one or by two.
-/

public section

namespace Nat

/-- The binomial identity `(n choose k) (n - k) = (k + 1) (n choose (k + 1))` in a ring. When
`n < k` both sides vanish. -/
theorem cast_choose_mul_sub {R : Type*} [Ring R] (n k : ℕ) :
    (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R) := by
  rcases le_or_gt k n with h | h
  · rw [← cast_sub h, ← cast_mul, ← choose_succ_right_eq, cast_mul,
      cast_succ]
    exact (cast_commute _ _).eq
  · simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (h.trans (lt_succ_self k))]

/-- Strict log-concavity of consecutive binomial coefficients in an ordered ring, when the
middle coefficient has degree at most the upper index. -/
theorem cast_choose_mul_choose_lt_sq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n j : ℕ} (hj : j + 1 ≤ n) :
    (n.choose j : R) * n.choose (j + 2) < (n.choose (j + 1) : R) ^ 2 := by
  let q : R := ((n - (j + 1) : ℕ) : R)
  have hq : 0 ≤ q := by positivity
  have hc : (n - j : ℕ) = (n - (j + 1)) + 1 := by omega
  have h₁ : (n.choose (j + 1) : R) * (j + 1) = n.choose j * (q + 1) := by
    have h := congrArg (fun t : ℕ ↦ (t : R)) (choose_succ_right_eq n j)
    push_cast [hc] at h
    simpa only [q] using h
  have h₂ : (n.choose (j + 2) : R) * (j + 2) = n.choose (j + 1) * q := by
    have h := congrArg (fun t : ℕ ↦ (t : R)) (choose_succ_right_eq n (j + 1))
    push_cast at h
    simpa only [q, add_assoc, one_add_one_eq_two] using h
  have hscale : 0 < (q + 1) * (j + 2) := by positivity
  apply (mul_lt_mul_iff_of_pos_right hscale).mp
  calc
    _ = ((n.choose j : R) * (q + 1)) * (n.choose (j + 2) * (j + 2)) := by ring
    _ = (n.choose (j + 1) : R) ^ 2 * ((j + 1) * q) := by rw [← h₁, h₂]; ring
    _ < _ := by
      have hpos : 0 < (n.choose (j + 1) : R) := by
        exact_mod_cast choose_pos hj
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hpos)
      nlinarith

section DivisionSemiring

variable {K : Type*} [DivisionSemiring K] [CharZero K]

/-- A product of inverse factorials is the binomial coefficient times the inverse factorial
of the sum. -/
theorem inv_factorial_mul_inv_factorial (m n : ℕ) :
    (m.factorial : K)⁻¹ * (n.factorial : K)⁻¹ =
      (choose (m + n) m : K) * ((m + n).factorial : K)⁻¹ := by
  rw [cast_add_choose K, div_eq_mul_inv,
    (cast_commute (m + n).factorial _).eq,
    mul_inv_cancel_right₀ (cast_ne_zero.mpr (factorial_ne_zero _)), ← mul_inv_rev]
  exact congrArg Inv.inv (cast_commute n.factorial (m.factorial : K)).eq

/-- Multiplying an inverse factorial by a binomial coefficient splits it into the inverse
factorials of the two complementary indices. -/
theorem inv_factorial_mul_choose (n i j : ℕ) (hij : i + j = n) :
    (n.factorial : K)⁻¹ * choose n i =
      (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ := by
  subst n
  rw [(commute_cast _ (choose (i + j) i)).eq]
  exact (inv_factorial_mul_inv_factorial i j).symm

/-- The sum of products of complementary inverse factorials:
`∑ i ≤ n, (i!)⁻¹ * ((n - i)!)⁻¹ = (n!)⁻¹ * 2 ^ n`. -/
theorem sum_range_inv_factorial_mul_inv_factorial (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i.factorial : K)⁻¹ * ((n - i).factorial : K)⁻¹ =
      (n.factorial : K)⁻¹ * 2 ^ n := by
  calc ∑ i ∈ Finset.range (n + 1), (i.factorial : K)⁻¹ * ((n - i).factorial : K)⁻¹
      = ∑ i ∈ Finset.range (n + 1), (n.factorial : K)⁻¹ * (n.choose i : K) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (inv_factorial_mul_choose n i (n - i)
          (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).symm
    _ = (n.factorial : K)⁻¹ * ∑ i ∈ Finset.range (n + 1), (n.choose i : K) :=
        (Finset.mul_sum ..).symm
    _ = (n.factorial : K)⁻¹ * 2 ^ n := by
        rw [← Nat.cast_sum, sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- The binomial ratio `C(n + 1, k + 1) / C(n, k) = (n + 1) / (k + 1)` for `k ≤ n`. -/
theorem cast_choose_add_one_div_cast_choose {n k : ℕ} (hk : k ≤ n) :
    ((n + 1).choose (k + 1) : K) / (n.choose k : K) = ((n : K) + 1) / ((k : K) + 1) := by
  rw [(cast_commute _ _).div_eq_div_iff (cast_ne_zero.mpr (choose_ne_zero hk))
    (cast_add_one_ne_zero k)]
  exact_mod_cast (add_one_mul_choose_eq n k).symm

/-- The binomial ratio `C(n + 2, k + 2) / C(n, k) = (n + 1) (n + 2) / ((k + 1) (k + 2))` for
`k ≤ n`. -/
theorem cast_choose_add_two_div_cast_choose {n k : ℕ} (hk : k ≤ n) :
    ((n + 2).choose (k + 2) : K) / (n.choose k : K) =
      ((n : K) + 1) * (n + 2) / (((k : K) + 1) * (k + 2)) := by
  -- Every term is a natural cast, so the identity is the cast of the one in `ℚ≥0`.
  have hk₁ : k + 1 ≤ n + 1 := Nat.add_le_add_right hk 1
  have h : ((n + 2).choose (k + 2) : ℚ≥0) / (n.choose k : ℚ≥0) =
      ((n : ℚ≥0) + 1) * (n + 2) / (((k : ℚ≥0) + 1) * (k + 2)) := by
    have h := cast_choose_add_one_div_cast_choose (K := ℚ≥0) hk₁
    push_cast at h
    rw [← div_mul_div_cancel₀ (cast_ne_zero.mpr (choose_ne_zero hk₁) :
      ((n + 1).choose (k + 1) : ℚ≥0) ≠ 0), h, cast_choose_add_one_div_cast_choose hk,
      _root_.div_mul_div_comm]
    ring
  simpa using congrArg (NNRat.cast : ℚ≥0 → K) h

end DivisionSemiring

end Nat
