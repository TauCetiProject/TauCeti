/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Polynomial.Coeff.List
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series

/-!
# Normalized factorial digit multiplication: reference values

The digits of a product are computed by multiplication followed by finite normalization,
`Polynomial.factorialDigitMul`. Zero times a digit sequence is zero. Kontsevich's element
`F = ∑_{n ≥ 0} P_n` has all digits one, and modulo `P_4`
`F² ≡ 1 + (3 - q) P_1 + (6 - 3q - q²) P_2 + (7 - 4q - 4q² + 2q³) P_3`.

The third digit shows the upward carry. In the square of the truncation `P_0 + P_1 + P_2`, the
factorial residual at position two is `q³ - q² - 3q + 5`, of degree three. The digit is its
remainder `6 - 3q - q²` modulo `q³ - 1`, and the quotient `1` is carried up with a minus sign, as
the next residual `-1`.

A polynomial given by a descending list `l` of integer coefficients is `ofCoeffList l.reverse`. The
empty list represents `0`, all of whose digits vanish; `[-1, 2]` represents `2 - q`, whose zeroth
and first digits are `1`; and `[1, 0]` represents `q`, whose first digit `-1` records the sign of
the quotient. Synthetic division of the list `[1, -1, -3, 5]` of the residual above, of degree
above the digit bound two, by `q³ - 1`, presented by the list `[0, 0, -1]` of its lower
coefficients, runs in the kernel. It returns the carry `[0, 0, 0, 1]`, which is `1` with leading
zeros, and the digit `[-1, -3, 6]`.
-/

open Finset Polynomial TauCeti.Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Zero times a digit sequence is zero. -/
example (b : ℕ → ℤ[X]) (n : ℕ) : factorialDigitMul 0 b n = 0 := by
  simp

/-- The first four digits of `F²` are `1`, `3 - q`, `6 - 3q - q²` and `7 - 4q - 4q² + 2q³`. -/
example : (kontsevich ℤ * kontsevich ℤ).factorialDigit 0 = 1 ∧
    (kontsevich ℤ * kontsevich ℤ).factorialDigit 1 = 3 - X ∧
    (kontsevich ℤ * kontsevich ℤ).factorialDigit 2 = 6 - 3 * X - X ^ 2 ∧
    (kontsevich ℤ * kontsevich ℤ).factorialDigit 3 = 7 - 4 * X - 4 * X ^ 2 + 2 * X ^ 3 := by
  let a : ℕ → ℤ[X] := fun m ↦ if m = 0 then 1 else if m = 1 then 3 - X else
    if m = 2 then 6 - 3 * X - X ^ 2 else 7 - 4 * X - 4 * X ^ 2 + 2 * X ^ 3
  have h1 : (3 - X : ℤ[X]).degree ≤ 1 := by compute_degree!
  have h2 : (6 - 3 * X - X ^ 2 : ℤ[X]).degree ≤ 2 := by compute_degree!
  have h3 : (7 - 4 * X - 4 * X ^ 2 + 2 * X ^ 3 : ℤ[X]).degree ≤ 3 := by compute_degree!
  have ha : ∀ m < 4, (a m).degree ≤ m := by
    intro m hm
    interval_cases m
    · simp [a]
    · simpa [a] using h1
    · simpa [a] using h2
    · simpa [a] using h3
  have h : ∑ m ∈ range 4, a m * factorialPoly ℤ m + factorialPoly ℤ 4 * (X ^ 2 - X - 1) =
      (∑ m ∈ range 4, 1 * factorialPoly ℤ m) * ∑ m ∈ range 4, 1 * factorialPoly ℤ m := by
    simp [a, sum_range_succ, factorialPoly_def, prod_range_succ]
    ring
  have hd (n : ℕ) (hn : n < 4) : (kontsevich ℤ * kontsevich ℤ).factorialDigit n = a n := by
    rw [kontsevich_def, factorialDigit_factorialSeries_mul_factorialSeries,
      factorialDigitMul_eq_of_lt _ _ hn]
    exact factorialDigit_eq_of_sum_add_eq ha h hn
  exact ⟨hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num), hd 3 (by norm_num)⟩

/-- **The upward carry.** In the square of the truncation `P_0 + P_1 + P_2` of `F`, the residual at
position two is `q³ - q² - 3q + 5`, an unnormalized candidate for the third digit. The normalized
digit differs from it by `q³ - 1`, and the next residual is the negated quotient `-1`. -/
example : ((∑ m ∈ range 3, factorialPoly ℤ m) ^ 2).factorialResidual 2 =
      X ^ 3 - X ^ 2 - 3 * X + 5 ∧
    ((∑ m ∈ range 3, factorialPoly ℤ m) ^ 2).factorialDigit 2 =
      X ^ 3 - X ^ 2 - 3 * X + 5 - (X ^ 3 - 1) ∧
    ((∑ m ∈ range 3, factorialPoly ℤ m) ^ 2).factorialResidual 3 = -1 := by
  let a : ℕ → ℤ[X] := fun m ↦ if m = 0 then 1 else if m = 1 then 3 - X else 6 - 3 * X - X ^ 2
  have h1 : (3 - X : ℤ[X]).degree ≤ 1 := by compute_degree!
  have h2 : (6 - 3 * X - X ^ 2 : ℤ[X]).degree ≤ 2 := by compute_degree!
  have ha : ∀ m < 3, (a m).degree ≤ m := by
    intro m hm
    interval_cases m
    · simp [a]
    · simpa [a] using h1
    · simpa [a] using h2
  have h2 : ∑ m ∈ range 2, a m * factorialPoly ℤ m +
      factorialPoly ℤ 2 * (X ^ 3 - X ^ 2 - 3 * X + 5) =
        (∑ m ∈ range 3, factorialPoly ℤ m) ^ 2 := by
    simp [a, sum_range_succ, factorialPoly_def, prod_range_succ]
    ring
  have h3 : ∑ m ∈ range 3, a m * factorialPoly ℤ m + factorialPoly ℤ 3 * (-1) =
      (∑ m ∈ range 3, factorialPoly ℤ m) ^ 2 := by
    simp [a, sum_range_succ, factorialPoly_def, prod_range_succ]
    ring
  refine ⟨factorialResidual_eq_of_sum_add_eq (fun m hm ↦ ha m (by omega)) h2, ?_,
    factorialResidual_eq_of_sum_add_eq ha h3⟩
  rw [factorialDigit_eq_of_sum_add_eq ha h3 (by norm_num)]
  simp only [a, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  ring

/-- The empty descending coefficient list represents `0`, all of whose digits vanish. -/
example (n : ℕ) : (ofCoeffList ([] : List ℤ).reverse).factorialDigit n = 0 := by
  simp

/-- The descending coefficient list `[-1, 2]` represents `2 - q`, whose zeroth and first digits are
both `1`. -/
example : ofCoeffList ([-1, 2] : List ℤ).reverse = 2 - X ∧
    (ofCoeffList ([-1, 2] : List ℤ).reverse).factorialDigit 0 = 1 ∧
    (ofCoeffList ([-1, 2] : List ℤ).reverse).factorialDigit 1 = 1 := by
  have h : ofCoeffList ([-1, 2] : List ℤ).reverse = ∑ i ∈ range 2, 1 * factorialPoly ℤ i := by
    simp [ofCoeffList_cons, sum_range_succ]
    ring
  have hd := factorialDigit_sum_mul_factorialPoly (R := ℤ) (a := fun _ ↦ 1) (N := 2)
    fun _ _ ↦ by simp
  rw [h]
  exact ⟨by simp [sum_range_succ]; ring, (hd 0).trans (by simp), (hd 1).trans (by simp)⟩

/-- The descending coefficient list `[1, 0]` represents `q`, whose first digit `-1` records the sign
of the quotient in the residual recursion. -/
example : ofCoeffList ([1, 0] : List ℤ).reverse = X ∧
    (ofCoeffList ([1, 0] : List ℤ).reverse).factorialDigit 1 = -1 := by
  have h : ofCoeffList ([1, 0] : List ℤ).reverse =
      ∑ i ∈ range 2, (if i = 0 then 1 else -1 : ℤ[X]) * factorialPoly ℤ i := by
    simp [ofCoeffList_cons, sum_range_succ]
  rw [h, factorialDigit_sum_mul_factorialPoly fun m hm ↦ by interval_cases m <;> simp]
  simp [sum_range_succ]

/-- The candidate `q³ - q² - 3q + 5` as the descending list `[1, -1, -3, 5]`, of degree above the
digit bound two. Synthetic division by `q³ - 1`, presented by the list `[0, 0, -1]` of its lower
coefficients, runs in the kernel. It returns the quotient `[0, 0, 0, 1]`, the carry `1` with
leading zeros, and the remainder `[-1, -3, 6]`, the normalized digit `6 - 3q - q²`; these are
Mathlib's `/ₘ` and `%ₘ`. -/
example : divByMonicList [0, 0, -1] ([1, -1, -3, 5] : List ℤ) = [0, 0, 0, 1] ∧
    modByMonicList [0, 0, -1] ([1, -1, -3, 5] : List ℤ) = [-1, -3, 6] ∧
    (X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]) /ₘ (X ^ 3 - 1) = 1 ∧
    (X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]) %ₘ (X ^ 3 - 1) = 6 - 3 * X - X ^ 2 := by
  have hq : divByMonicList [0, 0, -1] ([1, -1, -3, 5] : List ℤ) = [0, 0, 0, 1] := by decide
  have hr : modByMonicList [0, 0, -1] ([1, -1, -3, 5] : List ℤ) = [-1, -3, 6] := by decide
  have hl : ofCoeffList ([1, -1, -3, 5] : List ℤ).reverse = X ^ 3 - X ^ 2 - 3 * X + 5 := by
    simp [ofCoeffList_cons]
    ring
  have ht : X ^ ([0, 0, -1] : List ℤ).length + ofCoeffList ([0, 0, -1] : List ℤ).reverse =
      (X ^ 3 - 1 : ℤ[X]) := by
    simp [ofCoeffList_cons]
    ring
  refine ⟨hq, hr, ?_, ?_⟩
  · rw [← hl, ← ht, ← ofCoeffList_reverse_divByMonicList, hq]
    simp [ofCoeffList_cons]
  · rw [← hl, ← ht, ← ofCoeffList_reverse_modByMonicList, hr]
    simp [ofCoeffList_cons]
    ring

end TauCeti.Examples
