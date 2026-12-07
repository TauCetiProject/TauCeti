/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# The continued fraction of `√2`

Since `(√2 - 1)⁻¹ = √2 + 1 = 2 + (√2 - 1)`, the continued fraction algorithm applied to `√2`
returns the integer part `1` and then the integer part `2` forever: the continued fraction of `√2`
is `[1; 2, 2, …]`.

Its convergents `pₙ / qₙ` are `1/1, 3/2, 7/5, 17/12, 41/29, …`. Besides the second-order
recurrences `qₙ₊₂ = 2 qₙ₊₁ + qₙ` and `pₙ₊₂ = 2 pₙ₊₁ + pₙ` that every continued fraction with
partial quotients `2` satisfies, the convergents of `√2` obey the first-order rule of Theon of
Smyrna's side and diagonal numbers:

`qₙ₊₁ = pₙ + qₙ` and `pₙ₊₁ = pₙ + 2 qₙ`.

The rule shows that the signed error `qₙ √2 - pₙ` is multiplied by `1 - √2` at each step, which
gives the exact error

`qₙ √2 - pₙ = -(1 - √2) ^ (n + 1)`, so that `|qₙ √2 - pₙ| = (√2 - 1) ^ (n + 1)`.

Together with the golden ratio `[1; 1, 1, …]`, this is the simplest explicit continued fraction of
a quadratic irrational. It makes the general facts about convergents, best approximations and the
three-gap theorem computable at `√2`.

## Main results

* `Real.floor_sqrt_two`, `Real.fract_sqrt_two`: the integer part `1` and the fractional part
  `√2 - 1` of `√2`.
* `TauCeti.partDens_of_sqrt_two`, `Real.partQuot_sqrt_two`: every partial denominator of
  `GenContFract.of √2` is `2`.
* `Real.convNum_sqrt_two_zero`, `Real.convDen_sqrt_two_succ`, `Real.convNum_sqrt_two_succ`: the
  first-order recurrences for the convergents of `√2`.
* `Real.convErr_sqrt_two`, `Real.abs_convErr_sqrt_two`: the exact error of the `n`-th convergent.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., ch. X,
  §§10.12–10.13 (periodic continued fractions and some special quadratic surds).
* T. L. Heath, *A History of Greek Mathematics*, vol. I, on the side and diagonal numbers of
  Theon of Smyrna.
-/

public section

open GenContFract (of IntFractPair)
open Real

namespace TauCeti

/-- The integer part of `√2` is `1`. -/
@[simp]
theorem _root_.Real.floor_sqrt_two : ⌊√2⌋ = 1 := by
  simpa using floor_real_sqrt_eq_nat_sqrt (a := 2)

/-- The fractional part of `√2` is `√2 - 1`. -/
theorem _root_.Real.fract_sqrt_two : Int.fract √2 = √2 - 1 := by
  rw [← Int.self_sub_floor, Real.floor_sqrt_two, Int.cast_one]

/-- After the first step, the continued fraction algorithm for `√2` returns the integer part `2`
and the fractional part `√2 - 1` at every step. -/
private theorem stream_sqrt_two (n : ℕ) : IntFractPair.stream √2 (n + 1) = some ⟨2, √2 - 1⟩ := by
  have hne : √2 - 1 ≠ 0 := by linarith [one_lt_sqrt_two]
  have hof : IntFractPair.of (√2 - 1)⁻¹ = ⟨2, √2 - 1⟩ := by
    have hfloor' : ⌊√2 + 1⌋ = 2 := by rw [Int.floor_add_one, Real.floor_sqrt_two]; norm_num
    simp [IntFractPair.of, inv_sqrt_two_sub_one, hfloor', Real.fract_sqrt_two]
  induction n with
  | zero =>
    rw [IntFractPair.stream_succ_of_some (p := ⟨1, √2 - 1⟩) _ hne, hof]
    simp [IntFractPair.stream, IntFractPair.of, Real.fract_sqrt_two]
  | succ n ih => rw [IntFractPair.stream_succ_of_some ih hne, hof]

/-- Every partial denominator of the continued fraction of `√2` is `2`: the continued fraction is
`[1; 2, 2, …]`. -/
@[simp]
theorem partDens_of_sqrt_two (n : ℕ) : (of √2).partDens.get? n = some 2 := by
  simpa using GenContFract.partDen_eq_s_b
    (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_sqrt_two n))

/-- Every natural partial quotient of `√2` is two. -/
@[simp]
theorem _root_.Real.partQuot_sqrt_two (k : ℕ) : Real.partQuot √2 k = 2 := by
  simp [Real.partQuot_def]

/-- The numerator of the zeroth convergent of `√2` is `⌊√2⌋ = 1`. -/
theorem _root_.Real.convNum_sqrt_two_zero : Real.convNum √2 0 = 1 := by
  rw [Real.convNum_zero, Real.floor_sqrt_two]

/-- The convergents of `√2` satisfy the first-order rule `qₙ₊₁ = pₙ + qₙ`,
`pₙ₊₁ = pₙ + 2 qₙ` of the side and diagonal numbers. -/
private theorem convDen_sqrt_two_succ_and_convNum_sqrt_two_succ (n : ℕ) :
    (Real.convDen √2 (n + 1) : ℤ) = Real.convNum √2 n + Real.convDen √2 n ∧
      Real.convNum √2 (n + 1) = Real.convNum √2 n + 2 * Real.convDen √2 n := by
  have h2 (k : ℕ) : (of √2).partDens.get? k = some ((2 : ℕ) : ℝ) := by simp
  induction n with
  | zero =>
    rw [Real.convDen_one (h2 0), Real.convNum_one (h2 0), ← Real.convNum_zero,
      Real.convNum_sqrt_two_zero, Real.convDen_zero]
    norm_num
  | succ n ih =>
    rw [Real.convDen_add_two (h2 (n + 1)), Real.convNum_add_two (h2 (n + 1))]
    push_cast
    exact ⟨by linear_combination ih.1 - ih.2, by linear_combination ih.2 - 2 * ih.1⟩

/-- The denominators of the convergents of `√2` satisfy `qₙ₊₁ = pₙ + qₙ`. -/
theorem _root_.Real.convDen_sqrt_two_succ (n : ℕ) :
    (Real.convDen √2 (n + 1) : ℤ) = Real.convNum √2 n + Real.convDen √2 n :=
  (convDen_sqrt_two_succ_and_convNum_sqrt_two_succ n).1

/-- The numerators of the convergents of `√2` satisfy `pₙ₊₁ = pₙ + 2 qₙ`. -/
theorem _root_.Real.convNum_sqrt_two_succ (n : ℕ) :
    Real.convNum √2 (n + 1) = Real.convNum √2 n + 2 * Real.convDen √2 n :=
  (convDen_sqrt_two_succ_and_convNum_sqrt_two_succ n).2

/-- The signed error `qₙ √2 - pₙ` of the `n`-th convergent of `√2` is `-(1 - √2) ^ (n + 1)`. -/
@[simp]
theorem _root_.Real.convErr_sqrt_two (n : ℕ) : Real.convErr √2 n = -(1 - √2) ^ (n + 1) := by
  have hsq : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  induction n with
  | zero =>
    rw [Real.convErr_def, Real.convNum_sqrt_two_zero, Real.convDen_zero]
    push_cast
    ring
  | succ n ih =>
    have hq : (Real.convDen √2 (n + 1) : ℝ) = Real.convNum √2 n + Real.convDen √2 n := by
      exact_mod_cast Real.convDen_sqrt_two_succ n
    have hp : (Real.convNum √2 (n + 1) : ℝ) = Real.convNum √2 n + 2 * Real.convDen √2 n := by
      exact_mod_cast Real.convNum_sqrt_two_succ n
    rw [Real.convErr_def] at ih ⊢
    rw [hq, hp, pow_succ]
    linear_combination (1 - √2) * ih + (Real.convDen √2 n : ℝ) * hsq

/-- The absolute error `|qₙ √2 - pₙ|` of the `n`-th convergent of `√2` is `(√2 - 1) ^ (n + 1)`. -/
theorem _root_.Real.abs_convErr_sqrt_two (n : ℕ) :
    |Real.convErr √2 n| = (√2 - 1) ^ (n + 1) := by
  rw [Real.convErr_sqrt_two, abs_neg, abs_pow, abs_sub_comm,
    abs_of_pos (sub_pos.2 one_lt_sqrt_two)]

end TauCeti
