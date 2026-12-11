/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Lah numbers

The (unsigned) Lah numbers `L(n, k)` are the coefficients that express the rising factorial
`(x)ₙ = x (x + 1) ⋯ (x + n - 1)` in the basis of the falling factorials
`[x]ₖ = x (x - 1) ⋯ (x - k + 1)`:
`(x)ₙ = ∑_{k ≤ n} L(n, k) [x]ₖ`. With alternating signs they also express the falling
factorials in the basis of the rising ones: `[x]ₙ = ∑_{k ≤ n} (-1)^(n - k) L(n, k) (x)ₖ`.
For `1 ≤ k ≤ n`, `L(n, k) = C(n - 1, k - 1) n! / k!`, and `L(n, k)` counts the partitions of a
set of `n` elements into `k` nonempty linearly ordered blocks.

As for Mathlib's Stirling numbers `Nat.stirlingFirst` and `Nat.stirlingSecond`, the Lah numbers
are defined as natural numbers by their recurrence `L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) +
L(n, k)` with the boundary values `L(0, 0) = 1`, `L(0, k + 1) = 0` and `L(n + 1, 0) = 0`. The
two expansions in Pochhammer polynomials are in `TauCeti.RingTheory.Polynomial.Pochhammer`.

## Main declarations

* `Nat.lah`: the Lah numbers, defined by their recurrence.
* `Nat.lah_succ_succ`, `Nat.lah_succ_left`, `Nat.lah_succ_right`: the recurrence, with both
  indices, the first index, or the second index written as a successor.
* `Nat.lah_self`, `Nat.lah_one_right`, `Nat.lah_succ_self_left`: the values `L(n, n) = 1`,
  `L(n + 1, 1) = (n + 1)!` and `L(n + 1, n) = n (n + 1)`.
* `Nat.lah_succ_succ_mul_factorial`: the closed form `L(n + 1, k + 1) (k + 1)! = C(n, k) (n + 1)!`.
* `Nat.cast_lah_eq_choose_mul_factorial_div`: in a division semiring where `k!` is not zero,
  `L(n, k) = C(n - 1, k - 1) n! / k!` for `n ≠ 0` and `k ≠ 0`.
* `Nat.lah_eq_sum_stirlingFirst_mul_stirlingSecond`: the unsigned Lah triangle is the product
  of the unsigned first-kind and second-kind Stirling triangles.

## References

* Ch. A. Charalambides, *Enumerative Combinatorics*, Remark 8.6, pp. 304–305.
* [NIST Digital Library of Mathematical Functions, 5.2.9](https://dlmf.nist.gov/5.2.E9)
-/

public section

namespace Nat

/-- The Lah number `Nat.lah n k`: the number of partitions of a set of `n` elements into `k`
nonempty linearly ordered blocks. It is defined by the recurrence
`lah (n + 1) (k + 1) = (n + k + 1) * lah n (k + 1) + lah n k`, with the boundary values
`lah 0 0 = 1`, `lah 0 (k + 1) = 0` and `lah (n + 1) 0 = 0`. -/
def lah : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (n + k + 1) * lah n (k + 1) + lah n k

/-- `L(0, 0) = 1`. This is the case `n = 0` of `Nat.lah_self`, which is the `simp` lemma. -/
theorem lah_zero : lah 0 0 = 1 :=
  (rfl)

/-- `L(0, k + 1) = 0`. -/
@[simp]
theorem lah_zero_succ (k : ℕ) : lah 0 (k + 1) = 0 :=
  (rfl)

/-- `L(n + 1, 0) = 0`. -/
@[simp]
theorem lah_succ_zero (n : ℕ) : lah (n + 1) 0 = 0 :=
  (rfl)

/-- The recurrence `L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) + L(n, k)` of the Lah numbers. -/
theorem lah_succ_succ (n k : ℕ) :
    lah (n + 1) (k + 1) = (n + k + 1) * lah n (k + 1) + lah n k :=
  (rfl)

/-- The recurrence `L(n + 1, k) = (n + k) L(n, k) + L(n, k - 1)` of the Lah numbers, for
`k ≠ 0`. -/
theorem lah_succ_left (n k : ℕ) (hk : k ≠ 0) :
    lah (n + 1) k = (n + k) * lah n k + lah n (k - 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk)
  rw [lah_succ_succ, Nat.add_sub_cancel, add_assoc]

/-- The recurrence `L(n, k + 1) = (n + k) L(n - 1, k + 1) + L(n - 1, k)` of the Lah numbers, for
`n ≠ 0`. -/
theorem lah_succ_right (n k : ℕ) (hn : n ≠ 0) :
    lah n (k + 1) = (n + k) * lah (n - 1) (k + 1) + lah (n - 1) k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hn)
  rw [lah_succ_succ, Nat.add_sub_cancel, Nat.add_right_comm]

/-- `L(n, k) = 0` for `n < k`. -/
theorem lah_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → lah n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [lah_succ_succ, lah_eq_zero_of_lt (by omega : n < k + 1),
      lah_eq_zero_of_lt (by omega : n < k), mul_zero]

/-- `L(n, n) = 1`. -/
@[simp]
theorem lah_self (n : ℕ) : lah n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lah_succ_succ, lah_eq_zero_of_lt n.lt_succ_self, ih, mul_zero, zero_add]

/-- `L(n + 1, 1) = (n + 1)!`. -/
theorem lah_one_right (n : ℕ) : lah (n + 1) 1 = (n + 1)! := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lah_succ_succ, ih, lah_succ_zero, add_zero, factorial_succ (n + 1)]

/-- `L(n + 1, n) = n (n + 1)`. -/
theorem lah_succ_self_left (n : ℕ) : lah (n + 1) n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lah_succ_succ, ih, lah_self]
    linear_combination

/-- The closed form `L(n + 1, k + 1) (k + 1)! = C(n, k) (n + 1)!` of the Lah numbers. -/
theorem lah_succ_succ_mul_factorial (n k : ℕ) :
    lah (n + 1) (k + 1) * (k + 1)! = n.choose k * (n + 1)! := by
  induction n generalizing k with
  | zero => cases k <;> simp [lah_succ_succ]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [lah_succ_succ, lah_succ_zero, zero_add, factorial_one, mul_one,
        choose_zero_right, one_mul] at h ⊢
      rw [add_zero, h, factorial_succ (n + 1)]
    | succ j =>
      have hA := ih (j + 1)
      have hB := ih j
      have hf : (j + 1 + 1)! = (j + 2) * (j + 1)! := factorial_succ (j + 1)
      rw [lah_succ_succ, choose_succ_succ, factorial_succ (n + 1)]
      rcases le_or_gt j n with hjn | hnj
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
        have h := choose_succ_right_eq (j + m) j
        rw [Nat.add_sub_cancel_left] at h
        zify at hA hB hf h ⊢
        linear_combination ((j : ℤ) + m + j + 3) * hA + ((j : ℤ) + 2) * hB +
          (lah (j + m + 1) (j + 1) : ℤ) * hf + ((j + m + 1)! : ℤ) * h
      · rw [choose_eq_zero_of_lt hnj, choose_eq_zero_of_lt (by omega : n < j + 1),
          lah_eq_zero_of_lt (by omega : n + 1 < j + 1 + 1),
          lah_eq_zero_of_lt (by omega : n + 1 < j + 1)]
        simp

/-- The closed form `L(n, k) = C(n - 1, k - 1) n! / k!` of the Lah numbers for `n ≠ 0` and
`k ≠ 0`, in a division semiring where `k!` is not zero (for example one of characteristic
zero, with `hkf := Nat.cast_ne_zero.2 k.factorial_ne_zero`). Together with `Nat.lah_zero`,
`Nat.lah_zero_succ` and `Nat.lah_succ_zero` it determines `Nat.lah`. -/
theorem cast_lah_eq_choose_mul_factorial_div {K : Type*} [DivisionSemiring K] {n k : ℕ}
    (hn : n ≠ 0) (hk : k ≠ 0) (hkf : (k ! : K) ≠ 0) :
    (lah n k : K) = ((n - 1).choose (k - 1) : K) * (n ! : K) / (k ! : K) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk)
  rw [eq_div_iff hkf, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact_mod_cast congrArg (Nat.cast : ℕ → K) (lah_succ_succ_mul_factorial n k)

open Finset in
/-- The unsigned Lah numbers are the convolution of the two kinds of Stirling numbers.
This expresses the change from rising to falling factorials via ordinary powers. -/
theorem lah_eq_sum_stirlingFirst_mul_stirlingSecond (n k : ℕ) :
    lah n k = ∑ j ∈ range (n + 1), stirlingFirst n j * stirlingSecond j k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ k =>
      -- Shifting the summation index loses only the vanishing terms at zero and at n + 1.
      have hshift : ∑ j ∈ range (n + 1), stirlingFirst n (j + 1) * stirlingSecond (j + 1) (k + 1) =
          lah n (k + 1) := by
        rw [ih, sum_range_succ, sum_range_succ' _ n]
        simp [stirlingFirst_eq_zero_of_lt n.lt_succ_self]
      have hstep : ∑ j ∈ range (n + 1), stirlingFirst n j * stirlingSecond (j + 1) (k + 1) =
          (k + 1) * lah n (k + 1) + lah n k := by
        rw [ih, ih, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by rw [stirlingSecond_succ_succ, mul_add, mul_left_comm]
      rw [lah_succ_succ, sum_range_succ' _ (n + 1), stirlingFirst_succ_zero, zero_mul, add_zero]
      simp only [stirlingFirst_succ_succ, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
        hshift, hstep, add_assoc]

end Nat
