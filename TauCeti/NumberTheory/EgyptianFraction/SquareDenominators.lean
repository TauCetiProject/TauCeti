/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Sums of squares divisible by each square, and unit fractions with square denominators

Let `d : ι → ℕ` be a finite family of positive integers such that every `d i ^ 2` divides
`∑ j, d j ^ 2`. Write the sum as `q * s ^ 2` with `q` squarefree and `s > 0`. Then every `d i`
divides `s`, and the quotients `t i = s / d i` satisfy
`∑ i, 1 / t i ^ 2 = q`:
a representation of the squarefree integer `q` as a sum of unit fractions with square denominators.
Conversely, if `d i * t i = s` for all `i` and `∑ i, 1 / t i ^ 2` is an integer `q`, then
`∑ i, d i ^ 2 = q * s ^ 2`, and every `d i ^ 2` divides the sum. If some `d i` is `1`, then `s` is
the largest of the denominators `t i`, and all the others divide it.

The unit denominators can be split off: if `k` of the `t i` are equal to `1`, the others represent
`q - k`. Since every other term is at most `1 / 4`, this gives `q - k ≤ (r - k) / 4`, where `r` is
the number of terms. The bound `q ≤ r / 4` holds if there is no unit denominator, but not in
general, as the family `d = 1` on one index shows, where `q = r = 1`.

For the dimensions of a half-Frobenius integral fusion ring, this is the reduction of the
classification of the possible dimensions of given rank to a finite list of Egyptian fraction
problems.

## Main results

* `TauCeti.sum_one_div_sq_eq_iff`: the correspondence of the two equations when `d i * t i = s`.
* `TauCeti.dvd_of_sq_dvd_squarefree_mul_sq`: a square dividing `q * s ^ 2`, with `q` squarefree, is
  the square of a divisor of `s`.
* `TauCeti.dvd_and_sum_one_div_div_sq_eq`: the reduction, starting from the divisibilities.
* `TauCeti.sq_dvd_sum_sq_of_sum_one_div_sq_eq`: its converse.
* `TauCeti.sum_one_div_sq_ne_one_eq_iff`: splitting off the unit denominators.
* `TauCeti.sub_card_le_of_sum_one_div_sq_eq`,
  `TauCeti.le_card_div_four_of_sum_one_div_sq_eq`: the bounds in terms of the number of terms.

## References

* M. A. Alekseyev, W. Bruns, S. Palcoux, F. V. Petrov, *Classification of integral modular data up
  to rank 13*, arXiv:2302.01613v10, §4, Proposition 4.1.
-/

public section

namespace TauCeti

/-- If the square of `d` divides `q * s ^ 2` with `q` squarefree and `s ≠ 0`, then `d` divides
`s`. -/
theorem dvd_of_sq_dvd_squarefree_mul_sq {d q s : ℕ} (hq : Squarefree q) (hs : s ≠ 0)
    (h : d ^ 2 ∣ q * s ^ 2) : d ∣ s := by
  -- Divide `d` and `s` by their greatest common divisor `g`; what remains of `d` is a unit.
  obtain ⟨g, d, s, hg, hds, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hs))
  rw [mul_pow, mul_pow, ← mul_assoc] at h
  have hdq : d ^ 2 ∣ q :=
    (hds.pow 2 2).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right (pow_pos hg 2) h)
  rw [Nat.isUnit_iff.1 (hq d (sq d ▸ hdq)), one_mul]
  exact dvd_mul_left g s

section Correspondence

variable {ι : Type*} [Fintype ι]

/-- If `d i * t i = s ≠ 0` for all `i`, then the unit fractions `1 / t i ^ 2` add up to `q` exactly
when the squares `d i ^ 2` add up to `q * s ^ 2`. -/
theorem sum_one_div_sq_eq_iff {d t : ι → ℕ} {q s : ℕ} (hs : s ≠ 0) (h : ∀ i, d i * t i = s) :
    ∑ i, (1 : ℚ) / t i ^ 2 = q ↔ ∑ i, d i ^ 2 = q * s ^ 2 := by
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hs
  have ht (i : ι) : (1 : ℚ) / t i ^ 2 = d i ^ 2 / s ^ 2 := by
    have hti : (t i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h i ▸ hs))
    rw [div_eq_div_iff (pow_ne_zero 2 hti) (pow_ne_zero 2 hs'), one_mul, ← mul_pow]
    exact_mod_cast congrArg (· ^ 2) (h i).symm
  simp_rw [ht, ← Finset.sum_div]
  rw [div_eq_iff (pow_ne_zero 2 hs')]
  exact_mod_cast Iff.rfl

/-- **Squares dividing their sum.** Let `d` be a finite family of natural numbers such that every
`d i ^ 2` divides `∑ j, d j ^ 2 = q * s ^ 2`, with `q` squarefree and `s ≠ 0`. Then every `d i`
divides `s`, and the complementary divisors `s / d i` represent `q` as a sum of unit fractions
`1 / (s / d i) ^ 2`. -/
theorem dvd_and_sum_one_div_div_sq_eq {d : ι → ℕ} {q s : ℕ} (hq : Squarefree q) (hs : s ≠ 0)
    (hd : ∀ i, d i ^ 2 ∣ ∑ j, d j ^ 2) (hsum : ∑ i, d i ^ 2 = q * s ^ 2) :
    (∀ i, d i ∣ s) ∧ ∑ i, (1 : ℚ) / (s / d i : ℕ) ^ 2 = q := by
  have hds (i : ι) : d i ∣ s := dvd_of_sq_dvd_squarefree_mul_sq hq hs (hsum ▸ hd i)
  exact ⟨hds, (sum_one_div_sq_eq_iff hs fun i ↦ Nat.mul_div_cancel' (hds i)).2 hsum⟩

/-- **The converse reduction.** If `d i * t i = s ≠ 0` for all `i` and the unit fractions
`1 / t i ^ 2` add up to the natural number `q`, then every `d i ^ 2` divides `∑ j, d j ^ 2`. -/
theorem sq_dvd_sum_sq_of_sum_one_div_sq_eq {d t : ι → ℕ} {q s : ℕ} (hs : s ≠ 0)
    (h : ∀ i, d i * t i = s) (hsum : ∑ i, (1 : ℚ) / t i ^ 2 = q) (i : ι) :
    d i ^ 2 ∣ ∑ j, d j ^ 2 := by
  rw [(sum_one_div_sq_eq_iff hs h).1 hsum, ← h i, mul_pow]
  exact (dvd_mul_right _ _).mul_left q

end Correspondence

section UnitDenominators

variable {ι : Type*} [Fintype ι] (t : ι → ℕ)

/-- **Splitting off the unit denominators.** If `k` of the denominators `t i` are equal to `1`, then
the unit fractions `1 / t i ^ 2` add up to `q` exactly when those with `t i ≠ 1` add up to
`q - k`. -/
theorem sum_one_div_sq_ne_one_eq_iff (q : ℚ) :
    ∑ i with t i ≠ 1, (1 : ℚ) / t i ^ 2 = q - Finset.card {i | t i = 1} ↔
      ∑ i, (1 : ℚ) / t i ^ 2 = q := by
  have h1 : ∑ i with t i = 1, (1 : ℚ) / t i ^ 2 = Finset.card {i | t i = 1} := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2, Nat.cast_one, one_pow, div_one], Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i ↦ t i = 1, h1, eq_sub_iff_add_eq']

/-- **The rank bound.** If `r` unit fractions `1 / t i ^ 2` add up to `q`, and `k` of the
denominators are equal to `1`, then `q - k ≤ (r - k) / 4`. -/
theorem sub_card_le_of_sum_one_div_sq_eq {q : ℚ} (h : ∑ i, (1 : ℚ) / t i ^ 2 = q) :
    q - Finset.card {i | t i = 1} ≤ (Fintype.card ι - Finset.card {i | t i = 1}) / 4 := by
  rw [← (sum_one_div_sq_ne_one_eq_iff t q).2 h]
  have hcard : (Finset.card {i | t i ≠ 1} : ℚ) =
      Fintype.card ι - Finset.card {i | t i = 1} := by
    rw [eq_sub_iff_add_eq', ← Finset.card_univ]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ t i = 1
  rw [← hcard, div_eq_mul_inv, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
  -- A denominator other than `1` is `0` or at least `2`.
  obtain h0 | h2 : t i = 0 ∨ 2 ≤ t i := by
    have := (Finset.mem_filter.1 hi).2
    lia
  · simp [h0]
  · rw [one_div]
    have : (2 : ℚ) ≤ t i := by exact_mod_cast h2
    exact inv_anti₀ (by norm_num) (by nlinarith)

/-- If `r` unit fractions `1 / t i ^ 2`, none of them equal to `1`, add up to `q`, then
`q ≤ r / 4`. -/
theorem le_card_div_four_of_sum_one_div_sq_eq {q : ℚ} (h : ∑ i, (1 : ℚ) / t i ^ 2 = q)
    (ht : ∀ i, t i ≠ 1) : q ≤ Fintype.card ι / 4 := by
  simpa [ht] using sub_card_le_of_sum_one_div_sq_eq t h

/-- The hypothesis `t i ≠ 1` in `TauCeti.le_card_div_four_of_sum_one_div_sq_eq` is needed: the
single unit fraction `1 / 1 ^ 2` adds up to `1`, which is larger than `1 / 4`. -/
example : ∑ _i : Unit, (1 : ℚ) / (1 : ℕ) ^ 2 = 1 ∧ ¬(1 : ℚ) ≤ Fintype.card Unit / 4 := by
  norm_num

end UnitDenominators

end TauCeti
