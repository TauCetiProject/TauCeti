/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A product inequality for Eulerian numbers

Write `A(n, q) = TauCeti.eulerianNumber n q` for the descent-indexed Eulerian numbers. This file
proves that for `3 ≤ r < n`,

  `2 A(n, 3r - 2) < A(n, r - 1) (A(n, r - 1) - 1)`.

This is Lemma C.4 of Lawrence and Sawin, which they use to rule out a gap of length `r ≥ 3`
below the minimal occupied weight of an exterior-power realization of an Eulerian row; there the
row entry `A(n, 3r - 2)` must be at least `A(n, r - 1) (A(n, r - 1) - 1) / 2`. The source states
the range `3 ≤ r ≤ n - 2`; the inequality also holds at `r = n - 1`, where `A(n, 3r - 2) = 0`,
and fails at `r = n`, where `A(n, n - 1) = 1`. It also fails at `r = 2`, for instance at `n = 9`.

## Main results

* `TauCeti.two_mul_eulerianNumber_lt_eulerianNumber_mul_eulerianNumber_sub_one` — the product
  inequality.

## Implementation notes

Put `q = r - 1`, so that the claim reads `2 A(n, 3q + 1) < A(n, q) (A(n, q) - 1)`. If
`n ≤ 3q + 1` the left side vanishes. For `n ≤ 80` the inequality is checked by evaluating the
Eulerian rows with `TauCeti.eulerianRow`. For `n ≥ 81` let `u = ⌊√n⌋ + 1`. The lower bound
`(q + 1)ⁿ ≤ (n + 1) qⁿ + A(n, q)` gives `(q + 1)ⁿ ≤ 2 A(n, q)` for every `q ≤ u`, because
`((u + 1) / u)ⁿ ≥ 2 (n + 1)`. For `q ≤ u` this is compared with `A(n, 3q + 1) ≤ (3q + 2)ⁿ`, using
`9 (3q + 2) ≤ 8 (q + 1)²`. For `q > u` unimodality gives `A(n, q) ≥ A(n, u) ≥ (u + 1)ⁿ / 2`, which
is compared with `A(n, 3q + 1) ≤ n! ≤ nⁿ`, using `(u + 1)² > n + 2u`. Lawrence and Sawin argue the
large-`n` case similarly, with a logarithmic threshold in place of `⌊√n⌋ + 1`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix C, Lemma C.4.
-/

public section

namespace TauCeti

/-! ### Elementary estimates -/

/-- `A(n, q) ≥ 2` for `1 ≤ q ≤ n - 2`. -/
private lemma two_le_eulerianNumber {n q : ℕ} (hq : 1 ≤ q) (hqn : q + 2 ≤ n) :
    2 ≤ eulerianNumber n q := by
  have h1 : 2 ≤ eulerianNumber n 1 := by
    have h3 : ∀ m, m + 6 ≤ 2 ^ (m + 3) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; omega
    have := h3 (n - 3)
    rw [show n - 3 + 3 = n by omega] at this
    have := eulerianNumber_one_right_add_add_one n
    omega
  rcases le_or_gt (2 * q) n with h | h
  · exact h1.trans (eulerianNumber_le_of_le_of_two_mul_le hq h)
  · rw [← eulerianNumber_symm (by omega : q < n)]
    exact h1.trans (eulerianNumber_le_of_le_of_two_mul_le (by omega) (by omega))

/-- If `2 (n + 1) qⁿ ≤ (q + 1)ⁿ`, the lower bound `(q + 1)ⁿ ≤ (n + 1) qⁿ + A(n, q)` gives
`(q + 1)ⁿ ≤ 2 A(n, q)`. -/
private lemma add_one_pow_le_two_mul_eulerianNumber {n q : ℕ}
    (h : 2 * (n + 1) * q ^ n ≤ (q + 1) ^ n) : (q + 1) ^ n ≤ 2 * eulerianNumber n q := by
  have := add_one_pow_le_add_eulerianNumber n q
  linarith

/-- The hypothesis of `add_one_pow_le_two_mul_eulerianNumber` passes from `u` to every `q ≤ u`,
since `(q + 1) / q ≥ (u + 1) / u`. -/
private lemma two_mul_add_one_mul_pow_le_add_one_pow_of_le {n q u : ℕ} (hqu : q ≤ u)
    (h : 2 * (n + 1) * u ^ n ≤ (u + 1) ^ n) : 2 * (n + 1) * q ^ n ≤ (q + 1) ^ n := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · obtain rfl : q = 0 := by omega
    exact h
  have hm : (u + 1) ^ n * q ^ n ≤ (q + 1) ^ n * u ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) n
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hu n)
  calc 2 * (n + 1) * q ^ n * u ^ n = 2 * (n + 1) * u ^ n * q ^ n := by ring
    _ ≤ (u + 1) ^ n * q ^ n := Nat.mul_le_mul_right _ h
    _ ≤ (q + 1) ^ n * u ^ n := hm

/-- If `X ≤ 2 A` and `8 B + 2 X < X²`, then `2 B < A (A - 1)`: the function `y ↦ y² - 2 y` is
increasing for `y ≥ 1`. -/
private lemma two_mul_lt_mul_sub_one_of_le_two_mul {A B X : ℕ} (hX : X ≤ 2 * A)
    (h : 8 * B + 2 * X < X ^ 2) : 2 * B < A * (A - 1) := by
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp at h
    · exact hX
  have hA : 1 ≤ A := by omega
  zify [hA] at hX hX1 h ⊢
  -- `4 A (A - 1) - (X² - 2 X) = (2 A - X) (2 A + X - 2) ≥ 0`.
  nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℤ) ≤ 2 * A + X - 2)]

/-! ### The large-`n` estimates -/

/-- For `n ≥ 81` and `u = ⌊√n⌋ + 1`, `2 (n + 1) uⁿ ≤ (u + 1)ⁿ`. Indeed `(u + 1)ᵘ ≥ 2 uᵘ` by
Bernoulli's inequality and `n ≥ u (u - 2)`, so `((u + 1) / u)ⁿ ≥ 2 ^ (u - 2) ≥ 2 u² > 2 (n + 1)`
once `u ≥ 10`. -/
private lemma two_mul_add_one_mul_pow_le_sqrt_add_two_pow {n : ℕ} (hn : 81 ≤ n) :
    2 * (n + 1) * (Nat.sqrt n + 1) ^ n ≤ (Nat.sqrt n + 2) ^ n := by
  -- Write `⌊√n⌋ = s + 1`, so that `u = s + 2` with `s ≥ 8`, `u s ≤ n` and `n < u²`.
  obtain ⟨s, hs⟩ : ∃ s, Nat.sqrt n = s + 1 :=
    ⟨Nat.sqrt n - 1, by have := Nat.le_sqrt.2 (by omega : 9 * 9 ≤ n); omega⟩
  have hs8 : 8 ≤ s := by have := Nat.le_sqrt.2 (by omega : 9 * 9 ≤ n); omega
  have h1 : (s + 2) * s ≤ n := by
    have := Nat.sqrt_le n
    rw [hs] at this
    nlinarith
  have h2 : n + 1 ≤ (s + 2) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    rw [hs] at this
    nlinarith
  rw [hs]
  -- Bernoulli: `(s + 2) ^ (s + 2) + (s + 2) * (s + 2) ^ (s + 1) ≤ (s + 3) ^ (s + 2)`.
  have hB : 2 * (s + 2) ^ (s + 2) ≤ (s + 3) ^ (s + 2) := by
    have h := pow_add_mul_le_add_pow (a := s + 2) (b := 1) (Nat.zero_le _) (by omega) (s + 2)
    rw [Nat.cast_id, mul_one, ← pow_succ', show s + 2 - 1 + 1 = s + 2 by omega,
      show s + 2 + 1 = s + 3 by omega] at h
    linarith
  have hP : 2 ^ s * (s + 2) ^ ((s + 2) * s) ≤ (s + 3) ^ ((s + 2) * s) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hB s
  have h3 : 2 * (n + 1) ≤ 2 ^ s := by
    have h4 : ∀ m, 2 * (m + 10) ^ 2 ≤ 2 ^ (m + 8) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have : (m + 1 + 10) ^ 2 ≤ 2 * (m + 10) ^ 2 := by
          ring_nf; linarith [Nat.zero_le (m ^ 2)]
        rw [show m + 1 + 8 = m + 8 + 1 by omega, pow_succ 2 (m + 8)]
        omega
    have := h4 (s - 8)
    rw [show s - 8 + 10 = s + 2 by omega, show s - 8 + 8 = s by omega] at this
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  calc 2 * ((s + 2) * s + j + 1) * (s + 1 + 1) ^ ((s + 2) * s + j)
      ≤ 2 ^ s * (s + 2) ^ ((s + 2) * s + j) := Nat.mul_le_mul_right _ h3
    _ = 2 ^ s * (s + 2) ^ ((s + 2) * s) * (s + 2) ^ j := by rw [pow_add, mul_assoc]
    _ ≤ (s + 3) ^ ((s + 2) * s) * (s + 3) ^ j :=
        Nat.mul_le_mul hP (Nat.pow_le_pow_left (by omega) j)
    _ = (s + 1 + 2) ^ ((s + 2) * s + j) := by rw [← pow_add]

/-- For `q ≥ 2` and `n ≥ 24`, `8 (3q + 2)ⁿ + 2 (q + 1)ⁿ < (q + 1)²ⁿ`, from
`9 (3q + 2) ≤ 8 (q + 1)²` and `16 · 8ⁿ ≤ 9ⁿ`. -/
private lemma eight_mul_pow_add_two_mul_add_one_pow_lt_sq {n q : ℕ} (hq : 2 ≤ q) (hn : 24 ≤ n) :
    8 * (3 * q + 2) ^ n + 2 * (q + 1) ^ n < ((q + 1) ^ n) ^ 2 := by
  have h2 : 16 * 8 ^ n ≤ 9 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m _ ih => rw [pow_succ, pow_succ]; omega
  have h1 : 9 ^ n * (3 * q + 2) ^ n ≤ 8 ^ n * ((q + 1) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) n
  have h3 : 16 * (3 * q + 2) ^ n ≤ ((q + 1) ^ n) ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : 0 < 8) n)
    calc 8 ^ n * (16 * (3 * q + 2) ^ n) = 16 * 8 ^ n * (3 * q + 2) ^ n := by ring
      _ ≤ 9 ^ n * (3 * q + 2) ^ n := Nat.mul_le_mul_right _ h2
      _ ≤ 8 ^ n * ((q + 1) ^ n) ^ 2 := h1
  have h4 : 5 ≤ (q + 1) ^ n :=
    calc 5 ≤ 3 ^ n := (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ n)).trans' (by norm_num)
      _ ≤ (q + 1) ^ n := Nat.pow_le_pow_left (by omega) n
  nlinarith

/-- For `u ≥ 10` and `1 ≤ n < u²`, `8 nⁿ + 2 (u + 1)ⁿ < (u + 1)²ⁿ`: Bernoulli's inequality gives
`(u + 1)²ⁿ ≥ (n + 2u)ⁿ ≥ (1 + 2u) nⁿ`. -/
private lemma eight_mul_pow_self_add_two_mul_add_one_pow_lt_sq {n u : ℕ} (hu : 10 ≤ u)
    (hn : 1 ≤ n) (hnu : n < u ^ 2) :
    8 * n ^ n + 2 * (u + 1) ^ n < ((u + 1) ^ n) ^ 2 := by
  have h1 : (1 + 2 * u) * n ^ n ≤ ((u + 1) ^ n) ^ 2 := by
    have h := pow_add_mul_le_add_pow (a := n) (b := 2 * u) (Nat.zero_le _) (by omega) n
    rw [Nat.cast_id, mul_comm n (n ^ (n - 1)), ← pow_succ, Nat.sub_add_cancel hn] at h
    calc (1 + 2 * u) * n ^ n = n ^ n + n ^ n * (2 * u) := by ring
      _ ≤ (n + 2 * u) ^ n := h
      _ ≤ ((u + 1) ^ 2) ^ n := Nat.pow_le_pow_left (by nlinarith) n
      _ = ((u + 1) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : 11 ≤ (u + 1) ^ n := (by omega : 11 ≤ u + 1).trans (Nat.le_self_pow (by omega) _)
  have h3 := Nat.mul_le_mul_right (n ^ n) (by omega : 21 ≤ 1 + 2 * u)
  have h4 := Nat.mul_le_mul_right ((u + 1) ^ n) h2
  rw [← sq] at h4
  linarith

/-! ### The product inequality -/

/-- The product inequality for `n ≤ 80`, checked on the rows computed by `TauCeti.eulerianRow`. -/
private lemma two_mul_getD_eulerianRow_lt : ∀ n < 81, ∀ q < n, 2 ≤ q → 3 * q + 1 < n →
    2 * (eulerianRow n).getD (3 * q + 1) 0 <
      (eulerianRow n).getD q 0 * ((eulerianRow n).getD q 0 - 1) := by
  decide +kernel

/-- **Lawrence–Sawin, Lemma C.4.** For `3 ≤ r < n`,
`2 A(n, 3r - 2) < A(n, r - 1) (A(n, r - 1) - 1)`. Both bounds on `r` are needed: the inequality
fails at `r = 2` (for `n = 9`) and at `r = n`. -/
theorem two_mul_eulerianNumber_lt_eulerianNumber_mul_eulerianNumber_sub_one {n r : ℕ}
    (hr : 3 ≤ r) (hrn : r < n) :
    2 * eulerianNumber n (3 * r - 2) <
      eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [show 3 * (q + 1) - 2 = 3 * q + 1 by omega, Nat.add_sub_cancel]
  rcases le_or_gt n (3 * q + 1) with hqn | hqn
  · rw [eulerianNumber_eq_zero_of_le (by omega) hqn, mul_zero]
    have := two_le_eulerianNumber (n := n) (q := q) (by omega) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  rcases lt_or_ge n 81 with hn | hn
  · simpa only [getD_eulerianRow] using
      two_mul_getD_eulerianRow_lt n hn q (by omega) (by omega) hqn
  · -- Split at `u = ⌊√n⌋ + 1`, which satisfies `10 ≤ u` and `n < u²`.
    have hu := two_mul_add_one_mul_pow_le_sqrt_add_two_pow hn
    have hu10 : 10 ≤ Nat.sqrt n + 1 := by have := Nat.le_sqrt.2 (by omega : 9 * 9 ≤ n); omega
    have hnu : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
    rcases le_or_gt q (Nat.sqrt n + 1) with hqu | hqu
    · -- Small `q`: `(q + 1)ⁿ ≤ 2 A(n, q)` and `A(n, 3q + 1) ≤ (3q + 2)ⁿ`.
      have hA := add_one_pow_le_two_mul_eulerianNumber
        (two_mul_add_one_mul_pow_le_add_one_pow_of_le hqu hu)
      have hB : eulerianNumber n (3 * q + 1) ≤ (3 * q + 2) ^ n :=
        eulerianNumber_le_add_one_pow ..
      have hE := eight_mul_pow_add_two_mul_add_one_pow_lt_sq (q := q) (by omega) (by omega : 24 ≤ n)
      exact two_mul_lt_mul_sub_one_of_le_two_mul hA (by omega)
    · -- Large `q`: `A(n, q) ≥ A(n, u) ≥ (u + 1)ⁿ / 2` and `A(n, 3q + 1) ≤ n! ≤ nⁿ`.
      have hA := add_one_pow_le_two_mul_eulerianNumber hu
      have hmono := eulerianNumber_le_of_le_of_two_mul_le (n := n) hqu.le (by omega)
      have hB := (eulerianNumber_le_factorial n (3 * q + 1)).trans (Nat.factorial_le_pow n)
      have hE := eight_mul_pow_self_add_two_mul_add_one_pow_lt_sq hu10 (by omega : 1 ≤ n) hnu
      exact two_mul_lt_mul_sub_one_of_le_two_mul (hA.trans (by omega)) (by omega)

end TauCeti
