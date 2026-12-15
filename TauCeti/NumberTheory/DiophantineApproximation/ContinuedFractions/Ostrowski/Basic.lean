/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
public import Mathlib.Data.Finsupp.Weight

/-!
# Ostrowski digit strings

The convergent denominators `qₖ = ξ.convDen k` are the place values in Ostrowski numeration.
Mathlib’s `Finsupp.weight ξ.convDen b` evaluates a finitely supported string of natural digits.
`TauCeti.IsOstrowskiRep ξ b` requires each partial sum through position `k` to be less than
`qₖ₊₁`. For irrational `ξ`, `TauCeti.isOstrowskiRep_iff` characterizes this by the familiar
three digit conditions: the first digit is less than `a₁`, later digits are at most their
partial quotients, and a maximal digit forces the preceding digit to vanish.

The partial-sum formulation also locates the support from the value: an admissible string
is supported below `k` exactly when its value is less than `qₖ`. This relates digit strings
to the greedy decomposition of integers in convergent denominators.

## References

* M. Mittal and D. Sharma, *On the representation of an integer in Ostrowski and recurrence
  numeration systems*, arXiv:2409.06232, §1, conditions (i)–(iii) and equation (2), citing
  Allouche and Shallit, *Automatic Sequences*, Theorem 3.9.1.
-/

public section

namespace TauCeti

open Finset

/-- Each partial sum through position `k` is smaller than the next place value. -/
def IsOstrowskiRep (ξ : ℝ) (b : ℕ →₀ ℕ) : Prop :=
  ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1)

/-- The partial-sum characterization of admissibility. -/
theorem isOstrowskiRep_def (ξ : ℝ) (b : ℕ →₀ ℕ) :
    IsOstrowskiRep ξ b ↔
      ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1) := Iff.rfl

variable {ξ : ℝ} {b : ℕ →₀ ℕ}

/-- A digit string supported below `n` has value equal to its partial sum below `n`. -/
theorem weight_convDen_eq_sum_range {n : ℕ} (hs : b.support ⊆ range n) :
    Finsupp.weight ξ.convDen b = ∑ j ∈ range n, b j * ξ.convDen j := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset b hs
    (fun j d ↦ d • ξ.convDen j) (by simp)]
  simp only [smul_eq_mul]

/-- The zero digit string is admissible, even for rational inputs. -/
@[simp]
theorem isOstrowskiRep_zero (ξ : ℝ) : IsOstrowskiRep ξ 0 := by
  intro k
  simpa using ξ.convDen_pos (k + 1)

/-- The partial sum below `k` is smaller than its place value, including at `k = 0`. -/
theorem IsOstrowskiRep.sum_range_lt (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k := by
  cases k with
  | zero => simp
  | succ k => exact hb k

/-- The contribution of each digit is smaller than the next place value. -/
theorem IsOstrowskiRep.apply_mul_convDen_lt (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    b k * ξ.convDen k < ξ.convDen (k + 1) :=
  (single_le_sum (f := fun j ↦ b j * ξ.convDen j) (fun _ _ ↦ Nat.zero_le _)
    (self_mem_range_succ k)).trans_lt (hb k)

/-- The first digit is strictly smaller than the first partial quotient. -/
theorem IsOstrowskiRep.apply_zero_lt (hb : IsOstrowskiRep ξ b)
    (hξ : ¬(GenContFract.of ξ).TerminatedAt 0) :
    b 0 < ξ.partQuot 0 := by
  have h := hb 0
  simpa [Real.convDen_one_eq_partQuot hξ] using h

/-- A digit at a positive index is bounded by its partial quotient. -/
theorem IsOstrowskiRep.apply_succ_le (hb : IsOstrowskiRep ξ b) {k : ℕ}
    (hξ : ¬(GenContFract.of ξ).TerminatedAt (k + 1)) : b (k + 1) ≤ ξ.partQuot (k + 1) := by
  have hsum := hb (k + 1)
  rw [sum_range_succ, Real.convDen_add_two_eq_partQuot_mul_add hξ] at hsum
  have hmono : ξ.convDen k ≤ ξ.convDen (k + 1) := Real.monotone_convDen ξ k.le_succ
  by_contra h
  have hmul := Nat.mul_le_mul_right (ξ.convDen (k + 1)) (Nat.succ_le_of_lt (by omega :
    ξ.partQuot (k + 1) < b (k + 1)))
  simp only [Nat.succ_eq_add_one, add_mul, one_mul] at hmul
  omega

/-- A maximal digit at a positive index forces the preceding digit to be zero. -/
theorem IsOstrowskiRep.apply_eq_zero_of_succ_eq (hb : IsOstrowskiRep ξ b)
    {k : ℕ} (hξ : ¬(GenContFract.of ξ).TerminatedAt (k + 1))
    (h : b (k + 1) = ξ.partQuot (k + 1)) : b k = 0 := by
  have hsum := hb (k + 1)
  rw [sum_range_succ, h, Real.convDen_add_two_eq_partQuot_mul_add hξ] at hsum
  have hterm : b k * ξ.convDen k ≤ ∑ j ∈ range (k + 1), b j * ξ.convDen j :=
    single_le_sum (f := fun j ↦ b j * ξ.convDen j) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self k))
  nlinarith [ξ.convDen_pos k]

/-- Every digit is at most its partial quotient. No irrationality hypothesis is needed: after
termination the denominators are constant, so the digits vanish. -/
theorem IsOstrowskiRep.apply_le_partQuot (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    b k ≤ ξ.partQuot k := by
  rcases Nat.eq_zero_or_pos (b k) with h | h
  · exact h.trans_le (Nat.zero_le _)
  have hξ : ¬(GenContFract.of ξ).TerminatedAt k := Real.not_terminatedAt_of_convDen_lt
    ((Nat.le_mul_of_pos_left _ h).trans_lt (hb.apply_mul_convDen_lt k))
  cases k with
  | zero => exact (hb.apply_zero_lt hξ).le
  | succ k => exact hb.apply_succ_le hξ

/-- The three digit conditions imply all the partial-sum bounds. -/
theorem isOstrowskiRep_of_digits (hξ : Irrational ξ)
    (hzero : b 0 < ξ.partQuot 0)
    (hle : ∀ k, b (k + 1) ≤ ξ.partQuot (k + 1))
    (hmax : ∀ k, b (k + 1) = ξ.partQuot (k + 1) → b k = 0) :
    IsOstrowskiRep ξ b := by
  have hsum (n : ℕ) : ∑ j ∈ range n, b j * ξ.convDen j < ξ.convDen n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa [Real.convDen_one_eq_partQuot (hξ.not_of_terminatedAt 0)] using hzero
    | more k ih₀ ih₁ =>
      rw [sum_range_succ, Real.convDen_add_two_eq_partQuot_mul_add
        (hξ.not_of_terminatedAt (k + 1))]
      rcases (hle k).eq_or_lt with heq | hlt
      · have hprev := hmax k heq
        rw [sum_range_succ, hprev, zero_mul, add_zero, heq]
        omega
      · have hmul := Nat.mul_le_mul_right (ξ.convDen (k + 1))
          (Nat.succ_le_of_lt hlt)
        nlinarith
  exact fun k ↦ hsum (k + 1)

/-- Ostrowski admissibility is equivalent to the three digit conditions: the first digit
is strictly bounded, later digits are bounded, and a maximal digit has a zero predecessor. -/
theorem isOstrowskiRep_iff (hξ : Irrational ξ) :
    IsOstrowskiRep ξ b ↔
      b 0 < ξ.partQuot 0 ∧ (∀ k, b (k + 1) ≤ ξ.partQuot (k + 1)) ∧
        ∀ k, b (k + 1) = ξ.partQuot (k + 1) → b k = 0 := by
  exact ⟨fun hb ↦ ⟨hb.apply_zero_lt (hξ.not_of_terminatedAt 0),
    fun k ↦ hb.apply_succ_le (hξ.not_of_terminatedAt (k + 1)),
    fun k ↦ hb.apply_eq_zero_of_succ_eq (hξ.not_of_terminatedAt (k + 1))⟩,
    fun ⟨hzero, hle, hmax⟩ ↦
      isOstrowskiRep_of_digits hξ hzero hle hmax⟩

/-- An admissible string is supported below `k` exactly when its value is smaller than `qₖ`.
No irrationality hypothesis is needed for this support criterion. -/
theorem IsOstrowskiRep.support_subset_range_iff (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    b.support ⊆ range k ↔ Finsupp.weight ξ.convDen b < ξ.convDen k := by
  constructor
  · intro hs
    rw [weight_convDen_eq_sum_range hs]
    exact hb.sum_range_lt k
  · intro h j hj
    apply mem_range.mpr
    by_contra hjk
    exact (not_le_of_gt h) ((Real.monotone_convDen ξ (by omega : k ≤ j)).trans
      (Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.mp hj)))

end TauCeti
