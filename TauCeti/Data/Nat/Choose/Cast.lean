/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Cast.Basic

/-!
# Binomial coefficients and inverse factorials

The factorial quotient formula for a binomial coefficient gives identities between products of
inverse factorials in a characteristic-zero division semiring. These are the scalar identities
used in the multiplication and binomial formulas for divided powers.

In any non-associative ring, `Nat.cast_choose_mul_sub` casts the recurrence
`Nat.choose_succ_right_eq` with the subtraction `n - k` taken in the ring.
`Nat.cast_choose_succ_mul` is its form without subtraction, in any non-associative semiring.

In an ordered semiring of characteristic zero, `Nat.cast_choose_mul_choose_lt_sq_iff` states the
strict log-concavity of consecutive binomial coefficients.

In a characteristic-zero division semiring, `Nat.cast_choose_add_one_div_cast_choose` and
`Nat.cast_choose_add_two_div_cast_choose` give the ratios of binomial coefficients obtained by
raising both indices by one or by two. `Nat.cast_centralBinom_succ` gives the ratio of
successive central binomial coefficients. `Nat.two_mul_succ_mul_centralBinom_succ_div_four_pow_succ`
is the ratio recurrence for the normalized coefficients `C(2n, n) / 4 ^ n` in a division semiring
where `2 ≠ 0`.

In a characteristic-zero division semiring, `Nat.cast_add_choose_add_one` and
`Nat.cast_add_choose_sub_one` write the neighbours `C(r + t, r ± 1)` of a binomial coefficient
`C(r + t, r)` as multiples of it. In a division ring of characteristic zero,
`Nat.cast_add_choose_add_two` and `Nat.cast_add_choose_sub_two` do the same for `C(r + t, r ± 2)`.

In a division ring of characteristic zero,
`Nat.sum_antidiagonal_inv_factorial_mul_inv_factorial_succ_mul_neg_one_pow` gives the coefficients
of the Cauchy product of the series `∑ xⁿ / n!` and `∑ (-x)ⁿ / (n + 1)!`, that is of `exp x` and
`(1 - exp (-x)) / x`: they are those of `(exp x - 1) / x`.
-/

public section

namespace Nat

/-- The binomial identity `(n choose k) (n - k) = (k + 1) (n choose (k + 1))` in a
non-associative ring. When `n < k` both sides vanish. -/
theorem cast_choose_mul_sub {R : Type*} [NonAssocRing R] (n k : ℕ) :
    (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R) := by
  rcases le_or_gt k n with h | h
  · rw [← cast_sub h, ← cast_mul, ← choose_succ_right_eq, cast_mul,
      cast_succ]
    exact (cast_commute _ _).eq
  · simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (h.trans (lt_succ_self k))]

/-- The binomial identity `C(n, m + 1) (m + 1) = C(n, m) (n - m)` at `n = m + 1 + s`, where it
needs no subtraction, in a non-associative semiring. -/
theorem cast_choose_succ_mul {R : Type*} [NonAssocSemiring R] (m s : ℕ) :
    ((m + 1 + s).choose (m + 1) : R) * (m + 1) = (m + 1 + s).choose m * (s + 1) := by
  have h := choose_succ_right_eq (m + 1 + s) m
  rw [show m + 1 + s - m = s + 1 by omega] at h
  exact_mod_cast congrArg (Nat.cast : ℕ → R) h

/-- Strict log-concavity of consecutive binomial coefficients in an ordered semiring of
characteristic zero: `C(n, j) C(n, j + 2) < C(n, j + 1) ^ 2` exactly when `j + 1 ≤ n`. When
`n < j + 1` the right side vanishes. -/
theorem cast_choose_mul_choose_lt_sq_iff {R : Type*} [Semiring R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] {n j : ℕ} :
    (n.choose j : R) * n.choose (j + 2) < (n.choose (j + 1) : R) ^ 2 ↔ j + 1 ≤ n := by
  norm_cast
  refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
  · by_contra! hn
    simp [choose_eq_zero_of_lt hn] at h
  obtain ⟨q, rfl⟩ := exists_add_of_le hj
  have h₁ : (j + 1 + q).choose (j + 1) * (j + 1) = (j + 1 + q).choose j * (q + 1) := by
    simpa only [cast_id] using cast_choose_succ_mul (R := ℕ) j q
  have h₂ : (j + 1 + q).choose (j + 2) * (j + 2) = (j + 1 + q).choose (j + 1) * q := by
    rw [choose_succ_right_eq, Nat.add_sub_cancel_left]
  refine lt_of_mul_lt_mul_right (a := (q + 1) * (j + 2)) ?_ (zero_le _)
  calc
    _ = ((j + 1 + q).choose j * (q + 1)) * ((j + 1 + q).choose (j + 2) * (j + 2)) := by ring
    _ = (j + 1 + q).choose (j + 1) ^ 2 * ((j + 1) * q) := by rw [← h₁, h₂]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos (choose_pos hj) 2)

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

/-- Raising the lower index of `C(r + t, r)` by one multiplies it by `t / (r + 1)`. -/
theorem cast_add_choose_add_one (r t : ℕ) :
    ((r + t).choose (r + 1) : K) = (r + t).choose r * t / (r + 1) := by
  rw [eq_div_iff (cast_add_one_ne_zero r)]
  have h := choose_succ_right_eq (r + t) r
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast congrArg (Nat.cast : ℕ → K) h

/-- Lowering the lower index of `C(r + t, r)` by one, for `1 ≤ r`, multiplies it by
`r / (t + 1)`. -/
theorem cast_add_choose_sub_one {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    ((r + t).choose (r - 1) : K) = (r + t).choose r * r / (t + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, eq_div_iff (cast_add_one_ne_zero t), cast_succ]
  exact (cast_choose_succ_mul m t).symm

end DivisionSemiring

section DivisionRing

variable {K : Type*} [DivisionRing K] [CharZero K]

/-- Raising the lower index of `C(r + t, r)` by two multiplies it by
`t (t - 1) / ((r + 1) (r + 2))`. -/
theorem cast_add_choose_add_two (r t : ℕ) :
    ((r + t).choose (r + 2) : K) = (r + t).choose r * t * (t - 1) / ((r + 1) * (r + 2)) := by
  rw [eq_div_iff (by exact_mod_cast (Nat.mul_pos r.succ_pos (r + 1).succ_pos).ne')]
  -- Without the division, the identity is the cast of one between integers.
  have h : ((r + t).choose (r + 2) : ℤ) * ((r + 1) * (r + 2)) =
      (r + t).choose r * t * (t - 1) := by
    have h1 := cast_choose_mul_sub (R := ℤ) (r + t) r
    have h2 := cast_choose_mul_sub (R := ℤ) (r + t) (r + 1)
    push_cast at h1 h2
    linear_combination -((r : ℤ) + 1) * h2 - ((t : ℤ) - 1) * h1
  exact_mod_cast congrArg (Int.cast : ℤ → K) h

/-- Lowering the lower index of `C(r + t, r)` by two, for `2 ≤ r`, multiplies it by
`r (r - 1) / ((t + 1) (t + 2))`. -/
theorem cast_add_choose_sub_two {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ((r + t).choose (r - 2) : K) = (r + t).choose r * r * (r - 1) / ((t + 1) * (t + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel,
    eq_div_iff (by exact_mod_cast (Nat.mul_pos t.succ_pos (t + 1).succ_pos).ne')]
  -- Without the division, the identity is the cast of one between integers.
  have h : ((m + 2 + t).choose m : ℤ) * ((t + 1) * (t + 2)) =
      (m + 2 + t).choose (m + 2) * (m + 2 : ℕ) * ((m + 2 : ℕ) - 1) := by
    have h1 := cast_choose_succ_mul (R := ℤ) (m + 1) t
    have h2 := cast_choose_succ_mul (R := ℤ) m (t + 1)
    rw [show m + 1 + (t + 1) = m + 2 + t by omega] at h2
    push_cast at h1 h2 ⊢
    linear_combination -((t : ℤ) + 1) * h2 - ((m : ℤ) + 1) * h1
  exact_mod_cast congrArg (Int.cast : ℤ → K) h

end DivisionRing

/-- The ratio of successive central binomial coefficients, cast to a division semiring of
characteristic zero: `C(2n + 2, n + 1) = 2 (2n + 1) / (n + 1) · C(2n, n)`. -/
theorem cast_centralBinom_succ {K : Type*} [DivisionSemiring K] [CharZero K] (n : ℕ) :
    ((n + 1).centralBinom : K) = 2 * (2 * n + 1) / (n + 1) * n.centralBinom := by
  have h : ((n + 1).centralBinom : K) * (n + 1) = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast (mul_comm _ _).trans (succ_mul_centralBinom_succ n)
  -- `(n + 1)⁻¹` commutes with the cast of `C(2n, n)`, so the inverse moves to the right.
  have hc : Commute ((n + 1 : K)⁻¹) n.centralBinom := by
    exact_mod_cast (Nat.cast_commute (α := K) (n + 1) n.centralBinom).inv_left₀
  rw [div_eq_mul_inv, mul_assoc, hc.eq, ← mul_assoc, ← h,
    mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero n)]

/-- In a division semiring where `2 ≠ 0`, the normalized central binomial coefficients satisfy
`2 (n + 1) · C(2n + 2, n + 1) / 4 ^ (n + 1) = (2n + 1) · C(2n, n) / 4 ^ n`. -/
theorem two_mul_succ_mul_centralBinom_succ_div_four_pow_succ
    {K : Type*} [DivisionSemiring K] [NeZero (2 : K)] (n : ℕ) :
    2 * ((n : K) + 1) * ((n + 1).centralBinom / 4 ^ (n + 1)) =
      (2 * n + 1) * (n.centralBinom / 4 ^ n) := by
  have h4 : (4 : K) ≠ 0 := mt TauCeti.four_eq_zero_iff_two_eq_zero.1 two_ne_zero
  have h : 2 * (n + 1) * (n + 1).centralBinom = ((2 * n + 1) * n.centralBinom) * 4 := by
    rw [mul_assoc 2, Nat.succ_mul_centralBinom_succ n]
    ring
  have hK : 2 * ((n : K) + 1) * ((n + 1).centralBinom : K) =
      ((2 * n + 1) * (n.centralBinom : K)) * 4 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → K) h
  rw [← mul_div_assoc, ← mul_div_assoc, hK, pow_succ, mul_div_mul_right _ _ h4]

/-- The coefficients of the Cauchy product of the exponential series with the series
`∑ (n + 1)!⁻¹ (-x)ⁿ`: `∑_{i + j = n} (i!)⁻¹ ((j + 1)!)⁻¹ (-1)ʲ = ((n + 1)!)⁻¹`, in a division ring
of characteristic zero. -/
theorem sum_antidiagonal_inv_factorial_mul_inv_factorial_succ_mul_neg_one_pow
    {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      (p.1.factorial : K)⁻¹ * (((p.2 + 1).factorial : K)⁻¹ * (-1) ^ p.2) =
        ((n + 1).factorial : K)⁻¹ := by
  -- All terms are rational, so it suffices to prove the identity in `ℚ`.
  suffices hℚ : ∑ p ∈ Finset.antidiagonal n,
      (p.1.factorial : ℚ)⁻¹ * (((p.2 + 1).factorial : ℚ)⁻¹ * (-1) ^ p.2) =
        ((n + 1).factorial : ℚ)⁻¹ by
    simpa using congrArg (Rat.cast : ℚ → K) hℚ
  -- Multiplied by `(n + 1)!`, the term of index `(n - k, k)` is
  -- `-(-1)^(k + 1) (n + 1).choose (k + 1)`, and the alternating sum of these binomial coefficients
  -- is `1`, since the full alternating sum of binomial coefficients vanishes.
  have h := congrArg (Int.cast : ℤ → ℚ) (Int.alternating_sum_range_choose_of_ne n.succ_ne_zero)
  rw [Finset.sum_range_succ'] at h
  push_cast at h
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n - k).factorial : ℚ)⁻¹ * (((k + 1).factorial : ℚ)⁻¹ * (-1) ^ k) =
        -(((n + 1).factorial : ℚ)⁻¹ * ((-1) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ))) := by
    intro k hk
    have hk' : k + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_range_succ_iff.1 hk) 1
    rw [Nat.cast_choose ℚ hk', Nat.add_sub_add_right]
    field_simp
    ring
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, eq_neg_of_add_eq_zero_left h]
  simp

end Nat
