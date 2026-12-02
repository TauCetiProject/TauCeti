/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Data.Nat.Factorial.PFree.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binomial coefficients of multiples of `p` through the `p`-free factorial

For `p ≠ 0`, the factorial split `(k p)! = p ^ k * k! * f_p(k p)`, where `f_p` is the `p`-free
factorial `Nat.pFreeFactorial p`, compares the binomial coefficient of two multiples of `p` with
the binomial coefficient of the quotients:

`C(n p, m p) * f_p(m p) * f_p((n - m) p) = C(n, m) * f_p(n p)`.

The same holds for the generalised binomial coefficients `Ring.choose` at negative integers, up
to the sign `(-1) ^ (m (p - 1))`, which is `1` unless `p` is even:

`C(-n p, m p) * f_p(m p) * f_p(n p) = (-1) ^ (m (p - 1)) * C(-n, m) * f_p(n p + m p)`.

These identities compare the terms of index `l` and `l p` of a Möbius sum when proving
integrality of expressions built from binomial coefficients.

## Main results

* `Nat.choose_mul_pFreeFactorial_mul_pFreeFactorial`: the identity for `C(n p, m p)`, for
  `p ≠ 0` and all `n` and `m`; for `m > n` both sides are `0`.
* `Nat.add_sub_one_choose_mul_pFreeFactorial_mul_pFreeFactorial`:
  `C(n p + m p - 1, m p) * f_p(m p) * f_p(n p) = C(n + m - 1, m) * f_p(n p + m p)`.
* `Nat.ringChoose_neg_mul_pFreeFactorial_mul_pFreeFactorial`: the identity for `C(-n p, m p)`,
  for `p ≠ 0` and all `n` and `m`.

## References

* Hongjie Yu, *Comptage des systèmes locaux ℓ-adiques sur une courbe*, §7.2.2, the two
  identities before the case distinction in the proof of Théorème 7.2.3.
-/

public section

namespace Nat

variable {p : ℕ}

/-- **Binomial coefficients of multiples of `p`.** For `p ≠ 0` and all `n` and `m`,
`C(n p, m p) * f_p(m p) * f_p((n - m) p) = C(n, m) * f_p(n p)`, where `f_p` is the `p`-free
factorial. For `m > n` both binomial coefficients are `0`. -/
theorem choose_mul_pFreeFactorial_mul_pFreeFactorial (hp : p ≠ 0) (n m : ℕ) :
    (n * p).choose (m * p) * pFreeFactorial p (m * p) * pFreeFactorial p ((n - m) * p) =
      n.choose m * pFreeFactorial p (n * p) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  rcases lt_or_ge n m with h | h
  · rw [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right h hp0),
      zero_mul, zero_mul, zero_mul]
  have h1 := choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p h)
  have h2 := choose_mul_factorial_mul_factorial h
  rw [← Nat.sub_mul, factorial_mul_eq_pow_mul_factorial_mul_pFreeFactorial hp,
    factorial_mul_eq_pow_mul_factorial_mul_pFreeFactorial hp,
    factorial_mul_eq_pow_mul_factorial_mul_pFreeFactorial hp] at h1
  have hpow : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  -- Cancel the common factor `p ^ m * p ^ (n - m) * (m! * (n - m)!)`.
  have hK : 0 < p ^ m * p ^ (n - m) * (m ! * (n - m)!) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp0) (Nat.pow_pos hp0))
      (Nat.mul_pos (factorial_pos m) (factorial_pos (n - m)))
  refine Nat.eq_of_mul_eq_mul_left hK ?_
  calc p ^ m * p ^ (n - m) * (m ! * (n - m)!) * ((n * p).choose (m * p) *
          pFreeFactorial p (m * p) * pFreeFactorial p ((n - m) * p))
      = (n * p).choose (m * p) * (p ^ m * m ! * pFreeFactorial p (m * p)) *
          (p ^ (n - m) * (n - m)! * pFreeFactorial p ((n - m) * p)) := by ring
    _ = p ^ n * n ! * pFreeFactorial p (n * p) := h1
    _ = p ^ m * p ^ (n - m) * (m ! * (n - m)!) * (n.choose m * pFreeFactorial p (n * p)) := by
        rw [hpow, ← h2]
        ring

/-- For `p ≠ 0` and all `n` and `m`,
`C(n p + m p - 1, m p) * f_p(m p) * f_p(n p) = C(n + m - 1, m) * f_p(n p + m p)`, with truncated
subtraction: for `n = 0` both sides are `1` if `m = 0` and `0` otherwise. -/
theorem add_sub_one_choose_mul_pFreeFactorial_mul_pFreeFactorial (hp : p ≠ 0) (n m : ℕ) :
    (n * p + m * p - 1).choose (m * p) * pFreeFactorial p (m * p) * pFreeFactorial p (n * p) =
      (n + m - 1).choose m * pFreeFactorial p (n * p + m * p) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [zero_mul, zero_add, zero_add,
        choose_eq_zero_of_lt (Nat.sub_lt (Nat.mul_pos hm hp0) one_pos),
        choose_eq_zero_of_lt (Nat.sub_lt hm one_pos), zero_mul, zero_mul]
  have ha := choose_mul_pFreeFactorial_mul_pFreeFactorial hp (n + m) m
  rw [Nat.add_sub_cancel, Nat.add_mul] at ha
  -- `C(N - 1, M) * N = C(N, M) * (N - M)` for `N = n p + m p` and for `N = n + m`.
  have h1 := choose_mul_succ_eq (n * p + m * p - 1) (m * p)
  have h2 := choose_mul_succ_eq (n + m - 1) m
  rw [Nat.sub_add_cancel (Nat.add_pos_left (Nat.mul_pos hn0 hp0) _), Nat.add_sub_cancel] at h1
  rw [Nat.sub_add_cancel (Nat.add_pos_left hn0 m), Nat.add_sub_cancel] at h2
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.add_pos_left hn0 m) hp0) ?_
  calc (n + m) * p * ((n * p + m * p - 1).choose (m * p) * pFreeFactorial p (m * p) *
          pFreeFactorial p (n * p))
      = (n * p + m * p - 1).choose (m * p) * (n * p + m * p) * pFreeFactorial p (m * p) *
          pFreeFactorial p (n * p) := by ring
    _ = n * p * ((n * p + m * p).choose (m * p) * pFreeFactorial p (m * p) *
          pFreeFactorial p (n * p)) := by
        rw [h1]
        ring
    _ = p * ((n + m - 1).choose m * (n + m)) * pFreeFactorial p (n * p + m * p) := by
        rw [ha, h2]
        ring
    _ = (n + m) * p * ((n + m - 1).choose m * pFreeFactorial p (n * p + m * p)) := by ring

/-- **Generalised binomial coefficients of negative multiples of `p`.** For `p ≠ 0` and all `n`
and `m`,
`C(-n p, m p) * f_p(m p) * f_p(n p) = (-1) ^ (m (p - 1)) * C(-n, m) * f_p(n p + m p)`, where
`f_p` is the `p`-free factorial and `C` is `Ring.choose` on the integers. -/
theorem ringChoose_neg_mul_pFreeFactorial_mul_pFreeFactorial (hp : p ≠ 0) (n m : ℕ) :
    Ring.choose (-((n * p : ℕ) : ℤ)) (m * p) * pFreeFactorial p (m * p) *
        pFreeFactorial p (n * p) =
      (-1) ^ (m * (p - 1)) * Ring.choose (-(n : ℤ)) m * pFreeFactorial p (n * p + m * p) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [Ring.choose_zero_pos ℤ hm, Ring.choose_zero_pos ℤ (Nat.mul_pos hm hp0)]
  have e1 : ((n * p : ℕ) : ℤ) + ((m * p : ℕ) : ℤ) - 1 = ((n * p + m * p - 1 : ℕ) : ℤ) := by
    have h : 1 ≤ n * p + m * p := Nat.add_pos_left (Nat.mul_pos hn hp0) _
    omega
  have e2 : (n : ℤ) + (m : ℤ) - 1 = ((n + m - 1 : ℕ) : ℤ) := by omega
  have hc := congrArg (Nat.cast : ℕ → ℤ)
    (add_sub_one_choose_mul_pFreeFactorial_mul_pFreeFactorial hp n m)
  push_cast at hc
  have hsign : (-1 : ℤ) ^ (m * p) = (-1) ^ (m * (p - 1)) * (-1) ^ m := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hexp : m * (q + 1) = m * (q + 1 - 1) + m :=
      calc m * (q + 1) = m * q + m := by ring
        _ = m * (q + 1 - 1) + m := by rw [Nat.add_sub_cancel]
    rw [hexp, pow_add]
  simp only [Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
  rw [e1, e2, Ring.choose_natCast, Ring.choose_natCast, hsign]
  linear_combination (-1) ^ (m * (p - 1)) * (-1) ^ m * hc

/-! ### Examples -/

/-- `p = 3`, `n = 2`, `m = 1`: from `C(6, 3) = 20`, `C(2, 1) = 2` and `f_3(3) = 2`, the identity
gives `f_3(6) = 40`. -/
example : pFreeFactorial 3 6 = 40 := by
  have h := choose_mul_pFreeFactorial_mul_pFreeFactorial (p := 3) (by decide) 2 1
  have hC : (2 * 3).choose (1 * 3) = 20 := by decide
  have hc : (2 : ℕ).choose 1 = 2 := by decide
  have hf : pFreeFactorial 3 3 = 2 := by
    rw [pFreeFactorial_self]
    decide
  rw [hC, hc, hf, show 2 * 3 = 6 from rfl] at h
  omega

/-- `p = 2`, `n = m = 1`: with `f_2(2) = 1` and `f_2(4) = 3`, the identity for negative
arguments reads `C(-2, 2) = (-1) * C(-1, 1) * 3`, and `C(-1, 1) = -1`, so `C(-2, 2) = 3`. -/
example : Ring.choose (-2 : ℤ) 2 = 3 := by
  have h := ringChoose_neg_mul_pFreeFactorial_mul_pFreeFactorial (p := 2) (by decide) 1 1
  have hf2 : pFreeFactorial 2 2 = 1 := by
    rw [pFreeFactorial_self]
    decide
  have hf4 : pFreeFactorial 2 4 = 3 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pFreeFactorial_succ_of_dvd (by decide),
      pFreeFactorial_succ_of_not_dvd (by decide), hf2]
  simpa [hf2, hf4] using h

end Nat
