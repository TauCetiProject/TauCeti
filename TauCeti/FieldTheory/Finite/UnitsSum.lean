/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: `Nat.card_fun` and `Nat.card_units` count all tuples of units.
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.NatCard
-- Non-public: `Fin.sum_univ_succ` splits off the first unit.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Tuples of units with a given sum

Over a field with `q` elements, the number `aₙ(c)` of `n`-tuples of nonzero elements with sum `c`
satisfies `aₙ₊₁(c) = (q - 1) ^ n - aₙ(c)`: the first entry is determined by the other `n`, whose sum
may be anything but `c`. Hence `q * aₙ(0) = (q - 1) ^ n + (-1) ^ n * (q - 1)`, and
`q * aₙ(c) = (q - 1) ^ n - (-1) ^ n` for `c ≠ 0`. These are the numbers of diagonals of trace `c`
of invertible triangular matrices.

## Main results

* `TauCeti.natCard_mul_natCard_units_sum_eq`: the count for every `c`.
* `TauCeti.natCard_mul_natCard_units_sum_eq_zero`: the count for `c = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Lemma 1.10.14.
-/

public section

namespace TauCeti

variable {F : Type*} [DivisionRing F]

/-- Removing the first entry of a tuple of units with sum `c` leaves an arbitrary tuple of units
whose sum is not `c`. -/
private def unitsSumEquiv (n : ℕ) (c : F) :
    {x : Fin (n + 1) → Fˣ // ∑ i, (x i : F) = c} ≃ {x : Fin n → Fˣ // ¬ ∑ i, (x i : F) = c} where
  toFun x := ⟨Fin.tail x.val, fun h ↦ (x.val 0).ne_zero <| by
    have hx := x.property
    rw [Fin.sum_univ_succ] at hx
    exact add_eq_right.mp (hx.trans h.symm)⟩
  invFun y := ⟨Fin.cons (Units.mk0 (c - ∑ i, (y.val i : F))
    (sub_ne_zero.mpr (Ne.symm y.property))) y.val, by simp [Fin.sum_univ_succ]⟩
  left_inv x := by
    have hx := x.property
    rw [Fin.sum_univ_succ] at hx
    refine Subtype.ext ((congrArg (Fin.cons · _) (Units.ext ?_)).trans (Fin.cons_self_tail x.val))
    simp [Fin.tail, ← hx]
  right_inv y := Subtype.ext (by simp)

/-- **The number of tuples of units with sum `c`** over a field with `q` elements, multiplied by
`q`, is `(q - 1) ^ n + (-1) ^ n * (q - 1)` for `c = 0` and `(q - 1) ^ n - (-1) ^ n` for `c ≠ 0`.
Over an infinite division ring both sides are zero. -/
theorem natCard_mul_natCard_units_sum_eq {ι : Type*} [Fintype ι] [DecidableEq F] (c : F) :
    (Nat.card F : ℤ) * Nat.card {x : ι → Fˣ // ∑ i, (x i : F) = c} =
      ((Nat.card F : ℤ) - 1) ^ Fintype.card ι +
        (-1) ^ Fintype.card ι * if c = 0 then (Nat.card F : ℤ) - 1 else -1 := by
  rcases finite_or_infinite F with hF | hF
  swap
  · rw [Nat.card_eq_zero_of_infinite (α := F)]
    split_ifs <;> simp
  have key (n : ℕ) : (Nat.card F : ℤ) * Nat.card {x : Fin n → Fˣ // ∑ i, (x i : F) = c} =
      ((Nat.card F : ℤ) - 1) ^ n + (-1) ^ n * if c = 0 then (Nat.card F : ℤ) - 1 else -1 := by
    induction n with
    | zero =>
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · simp [hc, hc.symm]
    | succ n ih =>
      have hall := Nat.card_congr (Equiv.sumCompl fun x : Fin n → Fˣ ↦ ∑ i, (x i : F) = c)
      rw [Nat.card_sum, Nat.card_fun, Nat.card_fin, Nat.card_units] at hall
      have hall' := congrArg (Nat.cast (R := ℤ)) hall
      push_cast [Nat.cast_sub (Nat.card_pos (α := F))] at hall'
      rw [Nat.card_congr (unitsSumEquiv n c)]
      linear_combination (Nat.card F : ℤ) * hall' - ih
  let e := Fintype.equivFin ι
  have he : {x : ι → Fˣ // ∑ i, (x i : F) = c} ≃
      {x : Fin (Fintype.card ι) → Fˣ // ∑ i, (x i : F) = c} :=
    (e.arrowCongr (Equiv.refl Fˣ)).subtypeEquiv fun x ↦ by
      simp [e.symm.sum_comp fun i ↦ (x i : F)]
  rw [Nat.card_congr he, key]

/-- **The number of tuples of units with sum zero** over a field with `q` elements, multiplied by
`q`, is `(q - 1) ^ n + (-1) ^ n * (q - 1)`. Over an infinite division ring both sides are zero. -/
theorem natCard_mul_natCard_units_sum_eq_zero {ι : Type*} [Fintype ι] :
    (Nat.card F : ℤ) * Nat.card {x : ι → Fˣ // ∑ i, (x i : F) = 0} =
      ((Nat.card F : ℤ) - 1) ^ Fintype.card ι +
        (-1) ^ Fintype.card ι * ((Nat.card F : ℤ) - 1) := by
  classical
  simpa using natCard_mul_natCard_units_sum_eq (ι := ι) (0 : F)

end TauCeti

end
