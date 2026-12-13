/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.Basic
public import TauCeti.Data.Rat.NumDenDvd
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Zagier's coefficients and the one-three indices

Zagier's theorem evaluates the multiple zeta values of the indices `{2}^a, 3, {2}^b` in terms of
products of single zeta values: with `n = a + b + 1`,
```text
ζ({2}^a, 3, {2}^b) = ∑_{r=1}^{n} c(a, b, r) ζ(2r + 1) ζ({2}^(n - r)),
c(a, b, r) = 2 (-1)^r [binom(2r, 2b + 2) - (1 - 2^(-2r)) binom(2r, 2a + 1)],
```
where binomial coefficients above their top index vanish. This file defines the index
`{2}^a, 3, {2}^b` and the rational coefficients `c(a, b, r)`, and proves the arithmetic facts about
them that do not involve any zeta value. The denominator of `c(a, b, r)` divides `2^(2r - 1)`,
and for `a < r` the coefficient is nonzero, with `2`-adic valuation
`v₂(binom(2r, 2a + 1)) + 1 - 2r`. These dyadic properties are the arithmetic input of Brown's
proof that the motivic multiple zeta values of indices in `{2, 3}` are linearly independent, where
the cut matrices built from these coefficients are shown to be invertible by reduction modulo `2`.

Indices are descending, as in `TauCeti.MultipleZeta.Basic`. Zagier and Brown write indices
ascending, and an ascending index is the reverse of a descending one: since
`(oneThree a b).reverse = oneThree b a`, Zagier's ascending coefficient for the index `2^a 3 2^b`
is `zagierCoeff b a r`, the descending coefficient with `a` and `b` exchanged.

## Main definitions

* `TauCeti.MultipleZeta.oneThree a b`: the index `{2}^a, 3, {2}^b`.
* `TauCeti.MultipleZeta.zagierCoeff a b r`: Zagier's coefficient `c(a, b, r)`.

## Main statements

* `TauCeti.MultipleZeta.mem_oneThree`, `TauCeti.MultipleZeta.reverse_oneThree`,
  `TauCeti.MultipleZeta.sum_oneThree`, `TauCeti.MultipleZeta.admissible_oneThree`: the entries,
  reversal, weight `2a + 2b + 3` and admissibility of the one-three indices.
* `TauCeti.MultipleZeta.two_pow_mul_zagierCoeff`: `2^(2r - 1) c(a, b, r)` is the integer
  `(-1)^r (4^r (binom(2r, 2b + 2) - binom(2r, 2a + 1)) + binom(2r, 2a + 1))`.
* `TauCeti.MultipleZeta.den_zagierCoeff_dvd`: the denominator of `c(a, b, r)` divides
  `2^(2r - 1)`; in particular it is a power of `2`.
* `TauCeti.MultipleZeta.zagierCoeff_of_le`: for `r ≤ a`, `c(a, b, r) = 2 (-1)^r binom(2r, 2b + 2)`
  is an even integer.
* `TauCeti.MultipleZeta.padicValRat_two_zagierCoeff`, `TauCeti.MultipleZeta.zagierCoeff_ne_zero`:
  for `a < r`, `v₂(c(a, b, r)) = v₂(binom(2r, 2a + 1)) + 1 - 2r` and `c(a, b, r) ≠ 0`.

## References

* D. Zagier, *Evaluation of the multiple zeta values ζ(2, …, 2, 3, 2, …, 2)*, Ann. of Math. 175
  (2012), 977–1000, Theorem 1.
* F. Brown, *Mixed Tate motives over ℤ*, Ann. of Math. 175 (2012), 949–976, Theorem 4.3,
  Corollary 4.4 and §7.
-/

public section

namespace TauCeti

namespace MultipleZeta

/-! ### The one-three indices -/

/-- The descending index `{2}^a, 3, {2}^b = [2, …, 2, 3, 2, …, 2]`, with `a` twos before the
three and `b` twos after it. -/
def oneThree (a b : ℕ) : List ℕ := List.replicate a 2 ++ 3 :: List.replicate b 2

theorem oneThree_def (a b : ℕ) :
    oneThree a b = List.replicate a 2 ++ 3 :: List.replicate b 2 :=
  (rfl)

@[simp]
theorem oneThree_zero_left (b : ℕ) : oneThree 0 b = 3 :: List.replicate b 2 :=
  (rfl)

@[simp]
theorem oneThree_succ_left (a b : ℕ) : oneThree (a + 1) b = 2 :: oneThree a b :=
  (rfl)

/-- Reversing the one-three index exchanges the two strings of twos; this is the dictionary
between the descending and the ascending conventions. -/
@[simp]
theorem reverse_oneThree (a b : ℕ) : (oneThree a b).reverse = oneThree b a := by
  simp [oneThree_def]

@[simp]
theorem length_oneThree (a b : ℕ) : (oneThree a b).length = a + b + 1 := by
  simp [oneThree_def]
  omega

/-- The weight of `{2}^a, 3, {2}^b` is `2a + 2b + 3`. -/
@[simp]
theorem sum_oneThree (a b : ℕ) : (oneThree a b).sum = 2 * a + 2 * b + 3 := by
  simp [oneThree_def]
  ring

/-- The entries of `{2}^a, 3, {2}^b` are `3` and, when `a + b ≠ 0`, `2`. -/
@[simp]
theorem mem_oneThree {a b n : ℕ} : n ∈ oneThree a b ↔ n = 3 ∨ n = 2 ∧ a + b ≠ 0 := by
  simp only [oneThree_def, List.mem_append, List.mem_replicate, List.mem_cons]
  omega

/-- Every entry of a one-three index is at least `2`. -/
theorem two_le_of_mem_oneThree {a b n : ℕ} (hn : n ∈ oneThree a b) : 2 ≤ n := by
  rw [mem_oneThree] at hn
  omega

theorem admissible_oneThree (a b : ℕ) : Admissible (oneThree a b) :=
  admissible_iff.2
    ⟨positiveIndex_iff.2 fun _ hn ↦ (two_le_of_mem_oneThree hn).trans_lt' two_pos,
      fun _ hn ↦ two_le_of_mem_oneThree (List.mem_of_mem_head? hn)⟩

/-! ### Zagier's coefficients -/

/-- Zagier's coefficient
`c(a, b, r) = 2 (-1)^r [binom(2r, 2b + 2) - (1 - 2^(-2r)) binom(2r, 2a + 1)]`
of `ζ(2r + 1) ζ({2}^(a + b + 1 - r))` in the evaluation of the descending multiple zeta value
`ζ({2}^a, 3, {2}^b)`, for `1 ≤ r ≤ a + b + 1`. Binomial coefficients above their top index are
`0`. This is Zagier's coefficient for the ascending index `2^b 3 2^a`, that is, his coefficient
with `a` and `b` exchanged. -/
def zagierCoeff (a b r : ℕ) : ℚ :=
  2 * (-1) ^ r * ((2 * r).choose (2 * b + 2) -
    (1 - (2 ^ (2 * r))⁻¹) * (2 * r).choose (2 * a + 1))

theorem zagierCoeff_def (a b r : ℕ) :
    zagierCoeff a b r = 2 * (-1) ^ r * ((2 * r).choose (2 * b + 2) -
      (1 - (2 ^ (2 * r))⁻¹) * (2 * r).choose (2 * a + 1)) :=
  (rfl)

/-- The coefficient `c(a, b, r)` splits as the even integer
`2 (-1)^r (binom(2r, 2b + 2) - binom(2r, 2a + 1))` plus the dyadic fraction
`2 (-1)^r binom(2r, 2a + 1) / 2^(2r)`. -/
private theorem zagierCoeff_eq_add (a b r : ℕ) :
    zagierCoeff a b r = 2 * (-1) ^ r * ((2 * r).choose (2 * a + 1) : ℚ) / 2 ^ (2 * r) + 2 *
      (((-1) ^ r * (((2 * r).choose (2 * b + 2) : ℤ) - (2 * r).choose (2 * a + 1)) : ℤ) : ℚ) := by
  rw [zagierCoeff_def]
  push_cast
  ring

/-- `2^(2r - 1) c(a, b, r)` is the integer
`(-1)^r (4^r (binom(2r, 2b + 2) - binom(2r, 2a + 1)) + binom(2r, 2a + 1))`. -/
theorem two_pow_mul_zagierCoeff (a b r : ℕ) :
    (2 : ℚ) ^ (2 * r - 1) * zagierCoeff a b r =
      (((-1) ^ r * (4 ^ r * (((2 * r).choose (2 * b + 2) : ℤ) - (2 * r).choose (2 * a + 1)) +
        (2 * r).choose (2 * a + 1)) : ℤ) : ℚ) := by
  rcases r with _ | s
  · simp [zagierCoeff_def]
  rw [zagierCoeff_def, show 2 * (s + 1) - 1 = 2 * s + 1 by omega,
    show 2 * (s + 1) = (2 * s + 1) + 1 by omega]
  push_cast
  rw [show (4 : ℚ) ^ (s + 1) = 2 ^ (2 * s + 1 + 1) by
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring, pow_mul]; norm_num]
  field_simp
  ring

/-- The denominator of Zagier's coefficient `c(a, b, r)` divides `2^(2r - 1)`; in particular it
is a power of `2`. -/
theorem den_zagierCoeff_dvd (a b r : ℕ) : (zagierCoeff a b r).den ∣ 2 ^ (2 * r - 1) := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (2 : ℚ) ^ (2 * r - 1) * zagierCoeff a b r = z :=
    ⟨_, two_pow_mul_zagierCoeff a b r⟩
  have h := (Rat.den_dvd_iff_exists_mul_intCast_eq (zagierCoeff a b r) (2 ^ (2 * r - 1))).2
    ⟨z, by push_cast; rw [mul_comm, hz]⟩
  exact_mod_cast h

/-- For `r ≤ a` the dyadic part of `c(a, b, r)` vanishes and `c(a, b, r)` is the even integer
`2 (-1)^r binom(2r, 2b + 2)`. -/
theorem zagierCoeff_of_le (b : ℕ) {a r : ℕ} (h : r ≤ a) :
    zagierCoeff a b r = 2 * (-1) ^ r * (2 * r).choose (2 * b + 2) := by
  rw [zagierCoeff_def, Nat.choose_eq_zero_of_lt (by omega : 2 * r < 2 * a + 1)]
  simp

/-- For `a < r`, Zagier's coefficient is nonzero and its `2`-adic valuation is
`v₂(binom(2r, 2a + 1)) + 1 - 2r`. The dyadic part of `c(a, b, r)` has valuation at most `0`,
because `v₂(binom(2r, 2a + 1)) ≤ log₂(2r) < 2r`, while the integral part is even. -/
private theorem zagierCoeff_ne_zero_and_padicValRat (b : ℕ) {a r : ℕ} (h : a < r) :
    zagierCoeff a b r ≠ 0 ∧ padicValRat 2 (zagierCoeff a b r) =
      (multiplicity 2 ((2 * r).choose (2 * a + 1)) : ℤ) + 1 - 2 * r := by
  set C := (2 * r).choose (2 * a + 1)
  set Z : ℤ := (-1) ^ r * (((2 * r).choose (2 * b + 2) : ℤ) - C)
  have hC0 : C ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm : multiplicity 2 C < 2 * r := by
    rw [Nat.multiplicity_eq_factorization Nat.prime_two]
    exact (Nat.factorization_choose_le_log).trans_lt (Nat.log_lt_self 2 (by omega))
  have hneg : ((-1 : ℚ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hval_two : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) one_lt_two
  have hval_neg : padicValRat 2 ((-1 : ℚ) ^ r) = 0 := by
    simp [padicValRat.neg, padicValRat.one]
  set Y : ℚ := 2 * (-1) ^ r * (C : ℚ) / 2 ^ (2 * r)
  have hY : Y ≠ 0 := by positivity
  have hvY : padicValRat 2 Y = (multiplicity 2 C : ℤ) + 1 - 2 * r := by
    rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by exact_mod_cast hC0), padicValRat.mul (by norm_num) hneg,
      hval_neg, padicValRat.pow, hval_two, padicValRat.of_nat]
    push_cast
    ring
  have hc : zagierCoeff a b r = Y + 2 * (Z : ℚ) := zagierCoeff_eq_add a b r
  rw [hc]
  rcases eq_or_ne Z 0 with hZ | hZ
  · simpa [hZ] using ⟨hY, hvY⟩
  have hvX : 1 ≤ padicValRat 2 (2 * (Z : ℚ)) := by
    rw [padicValRat.mul (by norm_num) (by exact_mod_cast hZ), hval_two,
      padicValRat.of_int]
    omega
  have hlt : padicValRat 2 Y < padicValRat 2 (2 * (Z : ℚ)) := by omega
  have hsum : Y + 2 * (Z : ℚ) ≠ 0 := by
    intro hsum
    rw [eq_neg_of_add_eq_zero_left hsum, padicValRat.neg] at hlt
    exact hlt.false
  exact ⟨hsum, (padicValRat.add_eq_of_lt hsum hY (by exact_mod_cast mul_ne_zero two_ne_zero hZ)
    hlt).trans hvY⟩

/-- For `a < r`, Zagier's coefficient `c(a, b, r)` is nonzero. -/
theorem zagierCoeff_ne_zero (b : ℕ) {a r : ℕ} (h : a < r) : zagierCoeff a b r ≠ 0 :=
  (zagierCoeff_ne_zero_and_padicValRat b h).1

/-- For `a < r`, the `2`-adic valuation of Zagier's coefficient is
`v₂(c(a, b, r)) = v₂(binom(2r, 2a + 1)) + 1 - 2r`. -/
theorem padicValRat_two_zagierCoeff (b : ℕ) {a r : ℕ} (h : a < r) :
    padicValRat 2 (zagierCoeff a b r) =
      (multiplicity 2 ((2 * r).choose (2 * a + 1)) : ℤ) + 1 - 2 * r :=
  (zagierCoeff_ne_zero_and_padicValRat b h).2

/-! ### Examples -/

example : oneThree 0 0 = [3] := rfl
example : oneThree 1 0 = [2, 3] := rfl
example : oneThree 0 1 = [3, 2] := rfl

example : zagierCoeff 0 0 1 = 1 := by norm_num [zagierCoeff_def, Nat.choose]
example : zagierCoeff 1 0 1 = -2 := by norm_num [zagierCoeff_def, Nat.choose]
example : zagierCoeff 1 0 2 = 9 / 2 := by norm_num [zagierCoeff_def, Nat.choose]
example : zagierCoeff 0 1 1 = 3 := by norm_num [zagierCoeff_def, Nat.choose]
example : zagierCoeff 0 1 2 = -11 / 2 := by norm_num [zagierCoeff_def, Nat.choose]

/-- The weight-five coefficient matrix, with rows `ζ(3, 2)` and `ζ(2, 3)`, has determinant `5/2`. -/
example : !![zagierCoeff 0 1 1, zagierCoeff 0 1 2; zagierCoeff 1 0 1, zagierCoeff 1 0 2].det =
    5 / 2 := by
  norm_num [Matrix.det_fin_two_of, zagierCoeff_def, Nat.choose]

/-- The valuation formula at `c(1, 0, 2) = 9/2`: `v₂(binom(4, 3)) + 1 - 4 = 2 + 1 - 4 = -1`. -/
example : padicValRat 2 (zagierCoeff 1 0 2) = -1 := by
  have h : Nat.choose (2 * 2) (2 * 1 + 1) = 2 ^ 2 := by decide
  rw [padicValRat_two_zagierCoeff 0 (by norm_num : 1 < 2), h,
    multiplicity_pow_self_of_prime Nat.prime_two.prime]
  norm_num

end MultipleZeta

end TauCeti
