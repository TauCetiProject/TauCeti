/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Real powers of factorial products

The product of the powers `s` of `i!` and `(n - i)!` is bounded by the power `s` of `n!`, up to
a geometric factor. The estimate holds for every real `s`, including negative exponents,
because the intervening binomial coefficient lies between `1` and `2 ^ n`. Likewise the power `s`
of `(n + 1)!` is bounded by the power `s` of `n!` up to a geometric factor, since
`1 ≤ n + 1 ≤ 2 ^ n`.

For `m ≤ n`, the power `t` of `n!` is the power `t` of `m!` up to the geometric factor
`(2 ^ |t|) ^ (n (n - m))`, since `n! / m!` lies between `1` and `n ^ (n - m)`. The power `t` of
`(r n)!` is the power `r t` of `n!` up to the factor `(2 ^ |t|) ^ (r r n)`, in both directions,
since the multinomial coefficient `(r n)! / (n!) ^ r` lies between `1` and `2 ^ (r r n)`. These are
the comparisons between `(N!) ^ s` and `(M!) ^ (s / r)` for `M` near `r N` that the ramification
`x = t ^ r` of a Gevrey series needs.
-/

public section

open scoped Nat

namespace Nat

/-- `(r n)! ≤ 2 ^ (r r n) (n!) ^ r`: the multinomial coefficient `(r n)! / (n!) ^ r` is at most
`2 ^ (r r n)`. -/
theorem factorial_mul_le_two_pow_mul_factorial_pow (r n : ℕ) :
    (r * n)! ≤ 2 ^ (r * r * n) * n ! ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hc := choose_le_two_pow (r * n + n) n
    rw [show (r + 1) * n = r * n + n by ring, ← add_choose_mul_factorial_mul_factorial]
    calc (r * n + n).choose n * (r * n)! * n ! ≤ 2 ^ (r * n + n) * (2 ^ (r * r * n) * n ! ^ r) *
          n ! := by gcongr
      _ = 2 ^ (r * n + n + r * r * n) * n ! ^ (r + 1) := by ring
      _ ≤ 2 ^ ((r + 1) * (r + 1) * n) * n ! ^ (r + 1) := by
          gcongr
          nlinarith [Nat.zero_le (r * n)]

end Nat

namespace Real

/-- For `i ≤ n`, the product of the powers `s` of `i !` and `(n - i)!` is at most
`(2 ^ |s|) ^ n` times the power `s` of `n !`. -/
theorem factorial_rpow_mul_factorial_rpow_le {i n : ℕ} (hi : i ≤ n) (s : ℝ) :
    (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hc₁ : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hc₂ : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
  have hn : (n ! : ℝ) = n.choose i * (i ! * (n - i)!) := by
    rw [← mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have h := Real.rpow_le_two_rpow_abs_pow hc₁ hc₂ (-s)
  rw [abs_neg, Real.rpow_neg (by positivity)] at h
  rw [hn, Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  have hpos : (0 : ℝ) < (n.choose i : ℝ) ^ s := by positivity
  calc (1 : ℝ) = ((n.choose i : ℝ) ^ s)⁻¹ * (n.choose i : ℝ) ^ s := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((2 : ℝ) ^ |s|) ^ n * (n.choose i : ℝ) ^ s := by gcongr

/-- The power `s` of `(n + 1)!` is at most `(2 ^ |s|) ^ n` times the power `s` of `n !`, for
every real `s`. -/
theorem factorial_succ_rpow_le (n : ℕ) (s : ℝ) :
    ((n + 1)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hn : ((n + 1 : ℕ) : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n :=
    rpow_le_two_rpow_abs_pow (by exact_mod_cast Nat.succ_pos n)
      (by exact_mod_cast n.lt_two_pow_self) s
  rw [Nat.factorial_succ, Nat.cast_mul, mul_rpow (by positivity) (by positivity)]
  gcongr

/-- For `m ≤ n`, the power `t` of `n!` is at most `(2 ^ |t|) ^ (n (n - m))` times the power `t` of
`m!`, for every real `t`. -/
theorem factorial_rpow_le_of_le {m n : ℕ} (h : m ≤ n) (t : ℝ) :
    (n ! : ℝ) ^ t ≤ ((2 : ℝ) ^ |t|) ^ (n * (n - m)) * (m ! : ℝ) ^ t := by
  -- `n! = m! c` with `c = (m + 1) ⋯ n`, and `1 ≤ c ≤ n ^ (n - m) ≤ 2 ^ (n (n - m))`.
  set c := (m + 1).ascFactorial (n - m)
  have hn : (n ! : ℝ) = m ! * c := by
    rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial, Nat.add_sub_cancel' h]
  have hc₁ : (1 : ℝ) ≤ c := by exact_mod_cast Nat.ascFactorial_pos _ _
  have hc₂ : (c : ℝ) ≤ 2 ^ (n * (n - m)) := by
    have h₁ := Nat.ascFactorial_le_pow_add m (n - m)
    rw [Nat.add_sub_cancel' h] at h₁
    have h₂ : n ^ (n - m) ≤ 2 ^ (n * (n - m)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left n.lt_two_pow_self.le _
    exact_mod_cast h₁.trans h₂
  rw [hn, mul_rpow (by positivity) (by positivity), mul_comm]
  gcongr
  exact rpow_le_two_rpow_abs_pow hc₁ hc₂ t

/-- The multinomial coefficient `(r n)! / (n!) ^ r` as a real number between `1` and
`2 ^ (r r n)`. -/
private theorem exists_factorial_mul_eq (r n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ 2 ^ (r * r * n) ∧ ((r * n)! : ℝ) = c * (n ! : ℝ) ^ r := by
  have hc : n ! ^ r * Nat.multinomial (Finset.range r) (fun _ ↦ n) = (r * n)! := by
    simpa using Nat.multinomial_spec (Finset.range r) fun _ ↦ n
  refine ⟨Nat.multinomial (Finset.range r) fun _ ↦ n, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.multinomial_pos _ _
  · have h :
        n ! ^ r * Nat.multinomial (Finset.range r) (fun _ ↦ n) ≤ n ! ^ r * 2 ^ (r * r * n) := by
      rw [hc]
      exact (Nat.factorial_mul_le_two_pow_mul_factorial_pow r n).trans_eq (mul_comm _ _)
    exact_mod_cast Nat.le_of_mul_le_mul_left h (pow_pos n.factorial_pos r)
  · rw [← Nat.cast_pow, ← Nat.cast_mul, ← hc, Nat.mul_comm]

/-- The power `t` of `(r n)!` is at most `(2 ^ |t|) ^ (r r n)` times the power `r t` of `n!`, for
every real `t`. -/
theorem factorial_mul_rpow_le (r n : ℕ) (t : ℝ) :
    ((r * n)! : ℝ) ^ t ≤ ((2 : ℝ) ^ |t|) ^ (r * r * n) * (n ! : ℝ) ^ (r * t) := by
  obtain ⟨c, hc₁, hc₂, hc⟩ := exists_factorial_mul_eq r n
  rw [hc, mul_rpow (by positivity) (by positivity), ← rpow_natCast (n ! : ℝ) r,
    ← rpow_mul (by positivity)]
  gcongr
  exact rpow_le_two_rpow_abs_pow hc₁ hc₂ t

/-- The power `r t` of `n!` is at most `(2 ^ |t|) ^ (r r n)` times the power `t` of `(r n)!`, for
every real `t`. -/
theorem factorial_rpow_mul_le (r n : ℕ) (t : ℝ) :
    (n ! : ℝ) ^ (r * t) ≤ ((2 : ℝ) ^ |t|) ^ (r * r * n) * ((r * n)! : ℝ) ^ t := by
  obtain ⟨c, hc₁, hc₂, hc⟩ := exists_factorial_mul_eq r n
  have hct : 0 < c ^ t := by positivity
  have h := rpow_le_two_rpow_abs_pow hc₁ hc₂ (-t)
  rw [abs_neg, rpow_neg (by positivity)] at h
  rw [hc, mul_rpow (by positivity) (by positivity), ← rpow_natCast (n ! : ℝ) r,
    ← rpow_mul (by positivity)]
  calc (n ! : ℝ) ^ (r * t) = (c ^ t)⁻¹ * c ^ t * (n ! : ℝ) ^ (r * t) := by
        rw [inv_mul_cancel₀ hct.ne', one_mul]
    _ ≤ ((2 : ℝ) ^ |t|) ^ (r * r * n) * c ^ t * (n ! : ℝ) ^ (r * t) := by gcongr
    _ = _ := by ring

end Real
