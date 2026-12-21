/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Integer convergents and their signed errors

Write `ξ.convergent n = pₙ / qₙ` in lowest terms, with `q₀ = 1`. This file names the integers
`pₙ = ξ.convNum n` and `qₙ = ξ.convDen n` and the signed error `ξ.convErr n = qₙ ξ - pₙ`, and
proves the classical facts about them that the theory of best approximations and the three-gap
theorem are built from.

The integer data satisfy the recurrences `qₙ₊₂ = aₙ₊₂ qₙ₊₁ + qₙ` and `pₙ₊₂ = aₙ₊₂ pₙ₊₁ + pₙ`,
where `aₙ₊₂` is a natural number (Mathlib's partial denominator
`(GenContFract.of ξ).partDens.get? (n + 1)`), and the determinant identity
`pₙ qₙ₊₁ - pₙ₊₁ qₙ = (-1) ^ (n + 1)`.

The errors alternate in sign: before the expansion terminates, `qₙ ξ - pₙ` is positive exactly
for even `n`. From the alternation and the determinant identity, every error is controlled by its
neighbours:

* `|qₙ ξ - pₙ| qₙ₊₁ + |qₙ₊₁ ξ - pₙ₊₁| qₙ = 1`, hence `|qₙ ξ - pₙ| < 1 / qₙ₊₁` if the expansion
  has not terminated at `n + 1`;
* `|qₙ ξ - pₙ| = aₙ₊₂ |qₙ₊₁ ξ - pₙ₊₁| + |qₙ₊₂ ξ - pₙ₊₂|`, hence the errors strictly decrease in
  absolute value.

The facts of `TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic` about
`(ξ.convergent n).num` and `(ξ.convergent n).den`, such as `Real.num_convergent`,
`Real.den_convergent` and `Real.monotone_den_convergent`, apply to `pₙ` and `qₙ` by unfolding
`Real.convNum_def` and `Real.convDen_def`; `Real.monotone_convDen` states the last one for `qₙ`.

Mathlib's `GenContFract.abs_sub_convs_le` gives the bound `|qₙ ξ - pₙ| ≤ 1 / qₙ₊₁` only
non-strictly; the strict bound needs the next error to be nonzero.

## Main definitions

* `Real.convNum`, `Real.convDen`: the numerator and denominator of `ξ.convergent n`.
* `Real.convErr`: the signed error `qₙ ξ - pₙ`.
* `Real.partQuot`: the natural partial quotient, with zero used after termination.

## Main statements

* `Real.convDen_add_two`, `Real.convNum_add_two`: the recurrences.
* `Real.convDen_one_eq_partQuot`, `Real.convDen_add_two_eq_partQuot_mul_add`: the first
  denominator and its recurrence expressed using `Real.partQuot`.
* `Real.partQuot_eq_zero_iff`, `Real.one_le_partQuot`: the digit is zero at termination and
  positive otherwise.
* `Real.convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen`: the determinant identity.
* `Real.exists_eq_mul_convDen_add_mul_convDen`: two consecutive pairs `(qₙ, pₙ)`, `(qₙ₊₁, pₙ₊₁)`
  form a basis of `ℤ²`.
* `Real.mul_sub_eq_mul_convErr_add_mul_convErr`: the error is linear in these coordinates,
  `q ξ - p = a (qₙ ξ - pₙ) + b (qₙ₊₁ ξ - pₙ₊₁)` for `(q, p) = a (qₙ, pₙ) + b (qₙ₊₁, pₙ₊₁)`.
* `Real.not_terminatedAt_of_convDen_lt`: the expansion continues while the denominators grow.
* `Real.neg_one_pow_mul_convErr_pos`, `Real.convErr_eq_zero_iff`: before termination the error
  `qₙ ξ - pₙ` has sign `(-1) ^ n`; it vanishes exactly after termination.
* `Real.convErr_pos_iff`: the errors alternate in sign.
* `Real.abs_convErr_lt_inv_convDen_succ`, `Real.abs_convErr_le_inv_convDen_succ`:
  `|qₙ ξ - pₙ| < 1 / qₙ₊₁` if the expansion has not terminated at `n + 1`, and `≤` always.
* `Real.abs_convErr_succ_lt`, `Real.strictAnti_abs_convErr`: the errors strictly decrease in
  absolute value.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., ch. X,
  §§10.2, 10.4, 10.7 and 10.8.
* A. Ya. Khinchin, *Continued Fractions*, ch. I, §§2–4.
-/

public section

open GenContFract
open GenContFract (of)

namespace Real

variable {ξ : ℝ} {n : ℕ}

/-! ### Integer data -/

/-- The numerator `pₙ` of the `n`-th convergent `ξ.convergent n = pₙ / qₙ` of `ξ`, in lowest
terms. -/
noncomputable def convNum (ξ : ℝ) (n : ℕ) : ℤ := (ξ.convergent n).num

/-- The denominator `qₙ` of the `n`-th convergent `ξ.convergent n = pₙ / qₙ` of `ξ`, in lowest
terms. -/
noncomputable def convDen (ξ : ℝ) (n : ℕ) : ℕ := (ξ.convergent n).den

theorem convNum_def (ξ : ℝ) (n : ℕ) : ξ.convNum n = (ξ.convergent n).num := (rfl)

theorem convDen_def (ξ : ℝ) (n : ℕ) : ξ.convDen n = (ξ.convergent n).den := (rfl)

/-- The convergent is the reduced fraction `pₙ / qₙ`. -/
theorem convergent_eq_convNum_div_convDen (ξ : ℝ) (n : ℕ) :
    ξ.convergent n = ξ.convNum n / ξ.convDen n :=
  (Rat.num_div_den _).symm

theorem convDen_pos (ξ : ℝ) (n : ℕ) : 0 < ξ.convDen n :=
  (ξ.convergent n).pos

theorem cast_convDen_pos (ξ : ℝ) (n : ℕ) : (0 : ℝ) < ξ.convDen n :=
  Nat.cast_pos.2 (convDen_pos ξ n)

/-- The denominators `qₙ` of the convergents of a real number are monotone. -/
theorem monotone_convDen (ξ : ℝ) : Monotone ξ.convDen :=
  fun _ _ h ↦ by simpa only [convDen_def] using monotone_den_convergent ξ h

theorem isCoprime_convNum_convDen (ξ : ℝ) (n : ℕ) : IsCoprime (ξ.convNum n) (ξ.convDen n : ℤ) :=
  Rat.isCoprime_num_den _

@[simp]
theorem convNum_zero (ξ : ℝ) : ξ.convNum 0 = ⌊ξ⌋ := by
  simp [convNum, convergent_zero]

@[simp]
theorem convDen_zero (ξ : ℝ) : ξ.convDen 0 = 1 := by
  simp [convDen, convergent_zero]

/-- `q₁ = a₁`, where `a₁` is the first partial denominator. -/
theorem convDen_one {a : ℕ} (ha : (of ξ).partDens.get? 0 = some (a : ℝ)) : ξ.convDen 1 = a := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := first_den_eq hs
  rw [← den_convergent, hb] at h
  exact_mod_cast h

/-- `p₁ = a₁ ⌊ξ⌋ + 1`, where `a₁` is the first partial denominator. -/
theorem convNum_one {a : ℕ} (ha : (of ξ).partDens.get? 0 = some (a : ℝ)) :
    ξ.convNum 1 = a * ⌊ξ⌋ + 1 := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := first_num_eq hs
  rw [← num_convergent, hb, of_partNum_eq_one (partNum_eq_s_a hs), of_h_eq_floor] at h
  exact_mod_cast h

/-- The recurrence `qₙ₊₂ = aₙ₊₂ qₙ₊₁ + qₙ`, where `aₙ₊₂` is the partial denominator
`(of ξ).partDens.get? (n + 1)`. -/
theorem convDen_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convDen (n + 2) = a * ξ.convDen (n + 1) + ξ.convDen n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := dens_recurrence hs rfl rfl
  rw [of_partNum_eq_one (partNum_eq_s_a hs), hb, one_mul, ← den_convergent, ← den_convergent,
    ← den_convergent] at h
  exact_mod_cast h

/-- The recurrence `pₙ₊₂ = aₙ₊₂ pₙ₊₁ + pₙ`, where `aₙ₊₂` is the partial denominator
`(of ξ).partDens.get? (n + 1)`. -/
theorem convNum_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convNum (n + 2) = a * ξ.convNum (n + 1) + ξ.convNum n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := nums_recurrence hs rfl rfl
  rw [of_partNum_eq_one (partNum_eq_s_a hs), hb, one_mul, ← num_convergent, ← num_convergent,
    ← num_convergent] at h
  exact_mod_cast h

/-! ### Natural partial quotients

For irrational inputs, `Irrational.not_of_terminatedAt` supplies the nontermination hypotheses
at every index.
-/

/-- The partial quotient `aₖ₊₁` of `ξ`, or zero if the expansion has terminated at `k`. -/
noncomputable def partQuot (ξ : ℝ) (k : ℕ) : ℕ :=
  ⌊((of ξ).partDens.get? k).getD 0⌋₊

/-- `partQuot` is the natural floor of the partial denominator, with zero as the default. -/
theorem partQuot_def (ξ : ℝ) (k : ℕ) :
    ξ.partQuot k = ⌊((of ξ).partDens.get? k).getD 0⌋₊ := (rfl)

variable {k : ℕ}

/-- Before termination, the partial denominator at `k` is the natural digit `ξ.partQuot k`. -/
theorem partDens_get?_eq_some_partQuot_of_not_terminatedAt (h : ¬(of ξ).TerminatedAt k) :
    (of ξ).partDens.get? k = some (ξ.partQuot k : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h
  have hdigit : ξ.partQuot k = a := by
    simp only [partQuot_def, ha, Option.getD_some, Nat.floor_natCast]
  rw [hdigit, ha]

/-- If the digit at `k + 1` exists, then `qₖ₊₂ = aₖ₊₂ qₖ₊₁ + qₖ`. -/
theorem convDen_add_two_eq_partQuot_mul_add (h : ¬(of ξ).TerminatedAt (k + 1)) :
    ξ.convDen (k + 2) = ξ.partQuot (k + 1) * ξ.convDen (k + 1) + ξ.convDen k :=
  convDen_add_two (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- If the first partial quotient exists, it equals the denominator `ξ.convDen 1`. -/
theorem convDen_one_eq_partQuot (h : ¬(of ξ).TerminatedAt 0) : ξ.convDen 1 = ξ.partQuot 0 :=
  convDen_one (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- The digit `ξ.partQuot k` vanishes exactly when the expansion has terminated at `k`. -/
@[simp]
theorem partQuot_eq_zero_iff : ξ.partQuot k = 0 ↔ (of ξ).TerminatedAt k := by
  constructor
  · intro hzero
    by_contra h
    have hcast : (1 : ℝ) ≤ ξ.partQuot k :=
      of_one_le_get?_partDen (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)
    exact Nat.one_le_cast_iff_ne_zero.mp hcast hzero
  · intro h
    simp only [partQuot_def, terminatedAt_iff_partDen_none.mp h,
      Option.getD_none, Nat.floor_zero]

/-- The digit `ξ.partQuot k` is at least one if the expansion has not terminated at `k`. -/
theorem one_le_partQuot (h : ¬(of ξ).TerminatedAt k) : 1 ≤ ξ.partQuot k :=
  Nat.one_le_iff_ne_zero.mpr (mt partQuot_eq_zero_iff.mp h)

/-- The denominators strictly increase from index `1` on, as long as the expansion continues. -/
theorem convDen_succ_lt_convDen_add_two (h : ¬(of ξ).TerminatedAt (n + 1)) :
    ξ.convDen (n + 1) < ξ.convDen (n + 2) := by
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h
  have ha1 : 1 ≤ a := by exact_mod_cast of_one_le_get?_partDen ha
  rw [convDen_add_two ha]
  nlinarith [convDen_pos ξ n]

/-- The denominators are constant after termination, so an increase `qₙ < qₙ₊₁` shows that the
expansion has not terminated at `n`. -/
theorem not_terminatedAt_of_convDen_lt (h : ξ.convDen n < ξ.convDen (n + 1)) :
    ¬(of ξ).TerminatedAt n := fun ht ↦
  h.ne' (by rw [convDen_def, convDen_def, convergent_eq_of_terminatedAt ht n.le_succ])

/-- The denominators of the convergents of an irrational number strictly increase from index `1`
on. -/
theorem strictMono_convDen_succ (hξ : Irrational ξ) : StrictMono fun n ↦ ξ.convDen (n + 1) :=
  strictMono_nat_of_lt_succ fun _ ↦ convDen_succ_lt_convDen_add_two (hξ.not_of_terminatedAt _)

/-- The determinant identity `pₙ qₙ₊₁ - pₙ₊₁ qₙ = (-1) ^ (n + 1)`, as long as the expansion has
not terminated at `n`. -/
theorem convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen (h : ¬(of ξ).TerminatedAt n) :
    ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n = (-1) ^ (n + 1) := by
  have hdet := of_nums_mul_dens_succ_sub h
  rw [← num_convergent, ← num_convergent, ← den_convergent, ← den_convergent] at hdet
  have hR : (ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n : ℝ) =
      (-1) ^ (n + 1) := by
    simp only [convNum_def, convDen_def]
    linear_combination hdet
  exact_mod_cast hR

/-- As long as the expansion has not terminated at `n`, the pairs `(qₙ, pₙ)` and `(qₙ₊₁, pₙ₊₁)`
form a basis of `ℤ²`, by the determinant identity: every pair of integers `(q, p)` is an integer
combination `a (qₙ, pₙ) + b (qₙ₊₁, pₙ₊₁)`. -/
theorem exists_eq_mul_convDen_add_mul_convDen (h : ¬(of ξ).TerminatedAt n) (q p : ℤ) :
    ∃ a b : ℤ, q = a * ξ.convDen n + b * ξ.convDen (n + 1) ∧
      p = a * ξ.convNum n + b * ξ.convNum (n + 1) := by
  have hdet := convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen h
  have hD : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  exact ⟨(-1) ^ (n + 1) * (p * ξ.convDen (n + 1) - q * ξ.convNum (n + 1)),
    (-1) ^ (n + 1) * (q * ξ.convNum n - p * ξ.convDen n),
    by linear_combination (-q) * hD - q * (-1) ^ (n + 1) * hdet,
    by linear_combination (-p) * hD - p * (-1) ^ (n + 1) * hdet⟩

/-! ### The signed error -/

/-- The signed error `qₙ ξ - pₙ` of the `n`-th convergent `pₙ / qₙ` of `ξ`. -/
noncomputable def convErr (ξ : ℝ) (n : ℕ) : ℝ := ξ.convDen n * ξ - ξ.convNum n

theorem convErr_def (ξ : ℝ) (n : ℕ) : ξ.convErr n = ξ.convDen n * ξ - ξ.convNum n := (rfl)

/-- The error is linear in the coordinates of `exists_eq_mul_convDen_add_mul_convDen`: if
`(q, p) = a (qₙ, pₙ) + b (qₙ₊₁, pₙ₊₁)`, then `q ξ - p = a (qₙ ξ - pₙ) + b (qₙ₊₁ ξ - pₙ₊₁)`. -/
theorem mul_sub_eq_mul_convErr_add_mul_convErr {q p a b : ℤ}
    (hq : q = a * ξ.convDen n + b * ξ.convDen (n + 1))
    (hp : p = a * ξ.convNum n + b * ξ.convNum (n + 1)) :
    q * ξ - p = a * ξ.convErr n + b * ξ.convErr (n + 1) := by
  rw [convErr_def, convErr_def, hq, hp]
  push_cast
  ring

theorem convErr_eq_convDen_mul_sub_convergent (ξ : ℝ) (n : ℕ) :
    ξ.convErr n = ξ.convDen n * (ξ - ξ.convergent n) := by
  have hq := (cast_convDen_pos ξ n).ne'
  rw [convErr_def, convergent_eq_convNum_div_convDen]
  push_cast
  field_simp

/-- The zeroth error is the fractional part: `q₀ ξ - p₀ = ξ - ⌊ξ⌋`. -/
@[simp]
theorem convErr_zero (ξ : ℝ) : ξ.convErr 0 = Int.fract ξ := by
  simp [convErr_def, Int.self_sub_floor]

/-- The errors satisfy the same recurrence as the integer data:
`qₙ₊₂ ξ - pₙ₊₂ = aₙ₊₂ (qₙ₊₁ ξ - pₙ₊₁) + (qₙ ξ - pₙ)`. -/
theorem convErr_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convErr (n + 2) = a * ξ.convErr (n + 1) + ξ.convErr n := by
  simp only [convErr_def, convDen_add_two ha, convNum_add_two ha]
  push_cast
  ring

/-- The determinant identity for the errors:
`(qₙ ξ - pₙ) qₙ₊₁ - (qₙ₊₁ ξ - pₙ₊₁) qₙ = (-1) ^ n`. -/
theorem convErr_mul_convDen_succ_sub_convErr_succ_mul_convDen (h : ¬(of ξ).TerminatedAt n) :
    ξ.convErr n * ξ.convDen (n + 1) - ξ.convErr (n + 1) * ξ.convDen n = (-1) ^ n := by
  have hdet : (ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n : ℝ) =
      (-1) ^ (n + 1) := by
    exact_mod_cast convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen h
  rw [convErr_def, convErr_def]
  linear_combination -hdet

/-- Before termination, the error `qₙ ξ - pₙ` is nonzero and has the sign of `(-1) ^ n`. -/
theorem neg_one_pow_mul_convErr_pos (h : ¬(of ξ).TerminatedAt n) :
    0 < (-1) ^ n * ξ.convErr n := by
  rw [convErr_eq_convDen_mul_sub_convergent, mul_left_comm]
  exact mul_pos (cast_convDen_pos ξ n) (neg_one_pow_mul_sub_convergent_pos ξ h)

/-- The error `qₙ ξ - pₙ` vanishes once the expansion has terminated. -/
theorem convErr_eq_zero_of_terminatedAt (h : (of ξ).TerminatedAt n) : ξ.convErr n = 0 := by
  rw [convErr_eq_convDen_mul_sub_convergent, convergent_eq_self_of_terminatedAt h, sub_self,
    mul_zero]

/-- The error vanishes exactly when the expansion has terminated. -/
theorem convErr_eq_zero_iff : ξ.convErr n = 0 ↔ (of ξ).TerminatedAt n :=
  ⟨fun h ↦ by_contra fun ht ↦ (neg_one_pow_mul_convErr_pos ht).ne' (by rw [h, mul_zero]),
    convErr_eq_zero_of_terminatedAt⟩

theorem convErr_ne_zero (h : ¬(of ξ).TerminatedAt n) : ξ.convErr n ≠ 0 :=
  mt convErr_eq_zero_iff.1 h

theorem abs_convErr_pos (h : ¬(of ξ).TerminatedAt n) : 0 < |ξ.convErr n| :=
  abs_pos.2 (convErr_ne_zero h)

/-- The error `qₙ ξ - pₙ` has sign `(-1) ^ n` or vanishes. -/
theorem neg_one_pow_mul_convErr_nonneg (ξ : ℝ) (n : ℕ) : 0 ≤ (-1) ^ n * ξ.convErr n := by
  by_cases h : (of ξ).TerminatedAt n
  · rw [convErr_eq_zero_of_terminatedAt h, mul_zero]
  · exact (neg_one_pow_mul_convErr_pos h).le

/-- The absolute error is `(-1) ^ n (qₙ ξ - pₙ)`; this holds after termination too, where both
sides vanish. -/
theorem abs_convErr (ξ : ℝ) (n : ℕ) : |ξ.convErr n| = (-1) ^ n * ξ.convErr n := by
  rw [← abs_of_nonneg (neg_one_pow_mul_convErr_nonneg ξ n), abs_mul, abs_neg_one_pow, one_mul]

/-- **Alternation of the convergents.** Before termination, the error `qₙ ξ - pₙ` is positive
exactly for even `n`: the even convergents lie below `ξ` and the odd ones above. -/
theorem convErr_pos_iff (h : ¬(of ξ).TerminatedAt n) : 0 < ξ.convErr n ↔ Even n := by
  have hpos := neg_one_pow_mul_convErr_pos h
  rcases n.even_or_odd with he | ho
  · rw [he.neg_one_pow, one_mul] at hpos
    exact iff_of_true hpos he
  · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hpos
    exact iff_of_false hpos.not_gt (Nat.not_even_iff_odd.2 ho)

/-- Before termination, the error `qₙ ξ - pₙ` is negative exactly for odd `n`. -/
theorem convErr_neg_iff (h : ¬(of ξ).TerminatedAt n) : ξ.convErr n < 0 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← convErr_pos_iff h]
  exact ⟨fun h' ↦ h'.not_gt, fun h' ↦ (not_lt.1 h').lt_of_ne (convErr_ne_zero h)⟩

/-- `|qₙ ξ - pₙ| qₙ₊₁ + |qₙ₊₁ ξ - pₙ₊₁| qₙ = 1`, as long as the expansion has not terminated
at `n`. -/
theorem abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen
    (h : ¬(of ξ).TerminatedAt n) :
    |ξ.convErr n| * ξ.convDen (n + 1) + |ξ.convErr (n + 1)| * ξ.convDen n = 1 := by
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [abs_convErr, abs_convErr, pow_succ]
  linear_combination (-1) ^ n * convErr_mul_convDen_succ_sub_convErr_succ_mul_convDen h + hsq

/-- `|qₙ ξ - pₙ| < 1 / qₙ₊₁`, as long as the expansion has not terminated at `n + 1`. -/
theorem abs_convErr_lt_inv_convDen_succ (h : ¬(of ξ).TerminatedAt (n + 1)) :
    |ξ.convErr n| < 1 / ξ.convDen (n + 1) := by
  have key := abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen
    (mt (terminated_stable n.le_succ) h)
  have hpos : 0 < |ξ.convErr (n + 1)| * ξ.convDen n :=
    mul_pos (abs_convErr_pos h) (cast_convDen_pos ξ n)
  rw [lt_div_iff₀ (cast_convDen_pos ξ (n + 1))]
  linarith

/-- `|qₙ ξ - pₙ| ≤ 1 / qₙ₊₁` for every real number. The inequality is strict as long as the
expansion has not terminated at `n + 1`, by `Real.abs_convErr_lt_inv_convDen_succ`. -/
theorem abs_convErr_le_inv_convDen_succ (ξ : ℝ) (n : ℕ) :
    |ξ.convErr n| ≤ 1 / ξ.convDen (n + 1) := by
  have hq := cast_convDen_pos ξ n
  have h := abs_sub_convergent_le ξ n
  simp only [← convDen_def] at h
  rw [convErr_eq_convDen_mul_sub_convergent, abs_mul, abs_of_pos hq]
  calc ξ.convDen n * |ξ - ξ.convergent n|
      ≤ ξ.convDen n * (1 / (ξ.convDen n * ξ.convDen (n + 1))) := by gcongr
    _ = 1 / ξ.convDen (n + 1) := by field_simp

/-- `|qₙ ξ - pₙ| = aₙ₊₂ |qₙ₊₁ ξ - pₙ₊₁| + |qₙ₊₂ ξ - pₙ₊₂|`, where `aₙ₊₂` is the partial
denominator `(of ξ).partDens.get? (n + 1)`. -/
theorem abs_convErr_eq_mul_abs_convErr_succ_add {a : ℕ}
    (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    |ξ.convErr n| = a * |ξ.convErr (n + 1)| + |ξ.convErr (n + 2)| := by
  rw [abs_convErr, abs_convErr, abs_convErr, convErr_add_two ha]
  ring

/-- The errors strictly decrease in absolute value, `|qₙ₊₁ ξ - pₙ₊₁| < |qₙ ξ - pₙ|`, as long as
the expansion has not terminated at `n`. -/
theorem abs_convErr_succ_lt (h : ¬(of ξ).TerminatedAt n) :
    |ξ.convErr (n + 1)| < |ξ.convErr n| := by
  have hn := abs_convErr_pos h
  by_cases h₁ : (of ξ).TerminatedAt (n + 1)
  · rwa [convErr_eq_zero_iff.2 h₁, abs_zero]
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h₁
  have hn₁ := abs_convErr_pos h₁
  rw [abs_convErr_eq_mul_abs_convErr_succ_add ha]
  by_cases h₂ : (of ξ).TerminatedAt (n + 2)
  · -- The last partial denominator is at least `2`.
    have ha₂ : (2 : ℝ) ≤ a := two_le_of_partDen_of_terminatedAt_succ ha h₂
    rw [convErr_eq_zero_iff.2 h₂, abs_zero, add_zero]
    nlinarith
  · have ha₁ : (1 : ℝ) ≤ a := of_one_le_get?_partDen ha
    nlinarith [abs_convErr_pos h₂]

/-- The errors of the convergents of an irrational number strictly decrease in absolute value. -/
theorem strictAnti_abs_convErr (hξ : Irrational ξ) : StrictAnti fun n ↦ |ξ.convErr n| :=
  strictAnti_nat_of_succ_lt fun n ↦ abs_convErr_succ_lt (hξ.not_of_terminatedAt n)

end Real
