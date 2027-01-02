/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Fin.SplitAt
import TauCeti.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Finite stick breaking

Given `v_0, …, v_{n-1}` in a commutative ring, `stickBreaking v` is the tuple `t_0, …, t_n` with sum
`1` in which `t_i` is the fraction `v_i` of what the earlier entries leave of the sum, and the last
entry is the remainder. Explicitly, `t_i = v_i (1 - v_0) ⋯ (1 - v_{i-1})` for `i < n` and
`t_n = (1 - v_0) ⋯ (1 - v_{n-1})`.

Over a field the fractions are recovered as `v_i = t_i / (t_i + ⋯ + t_n)`.

## Main declarations

* `stickBreaking`: the tuple attached to a tuple of fractions.
* `stickBreaking_castSucc`, `stickBreaking_last`: the product formulas for its entries.
* `sum_stickBreaking`, `sum_Ici_stickBreaking`: its sum is `1`, and its tail sums are products.
* `stickBreaking_div_sum_Ici`, `stickBreaking_div_sum_Ici_eq`: over a field, the fractions are the
  ratios of the entries to the tail sums, and conversely the ratios of a tuple give back this tuple
  divided by its sum.
-/

public section

namespace TauCeti

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The tuple with sum `1` whose entry with index `i < n` is the fraction `v i` of what the earlier
entries leave of the sum, and whose last entry is the remainder. For `n = 0` it has the single entry
`1`. -/
def stickBreaking : {n : ℕ} → (Fin n → R) → Fin (n + 1) → R
  | 0, _ => 1
  | _ + 1, v => Fin.cons (v 0) ((1 - v 0) • stickBreaking (Fin.tail v))

@[simp]
lemma stickBreaking_nil (v : Fin 0 → R) : stickBreaking v = 1 := by
  rw [stickBreaking]

/-- The first entry is the first fraction, and the others are the stick breaking of the remaining
fractions, scaled by the remainder. -/
lemma stickBreaking_eq_cons (v : Fin (n + 1) → R) :
    stickBreaking v = Fin.cons (v 0) ((1 - v 0) • stickBreaking (Fin.tail v)) := by
  rw [stickBreaking]

@[simp]
lemma stickBreaking_zero (v : Fin (n + 1) → R) : stickBreaking v 0 = v 0 := by
  rw [stickBreaking_eq_cons, Fin.cons_zero]

@[simp]
lemma stickBreaking_succ (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    stickBreaking v i.succ = (1 - v 0) * stickBreaking (Fin.tail v) i := by
  rw [stickBreaking_eq_cons, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]

/-- The entries of a stick breaking have sum `1`. -/
@[simp]
lemma sum_stickBreaking (v : Fin n → R) : ∑ i, stickBreaking v i = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.sum_univ_succ (n := n + 1), ← Finset.mul_sum, ih]

/-- The entry with index `i < n` is the fraction `v i` of the product of the earlier remainders. -/
lemma stickBreaking_castSucc (v : Fin n → R) (i : Fin n) :
    stickBreaking v i.castSucc = v i * ∏ j with j < i, (1 - v j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.castSucc_succ, stickBreaking_succ, ih]
      simp [Finset.prod_filter, Fin.prod_univ_succ, mul_left_comm, Fin.tail]

/-- The last entry is the product of all remainders. -/
lemma stickBreaking_last (v : Fin n → R) :
    stickBreaking v (Fin.last n) = ∏ j, (1 - v j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Fin.succ_last, stickBreaking_succ, ih, Fin.prod_univ_succ]; rfl

/-- The sum of the entries from the index `i` on is the product of the earlier remainders. -/
lemma sum_Ici_stickBreaking (v : Fin n → R) (i : Fin (n + 1)) :
    ∑ l ∈ Finset.Ici i, stickBreaking v l = ∏ j with j.castSucc < i, (1 - v j) := by
  induction n with
  | zero => simp [Fin.fin_one_eq_zero i]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [Finset.Ici_zero_eq_univ]
    | succ i =>
      rw [Fin.sum_Ici_succ, Finset.prod_filter, Fin.prod_univ_succ]
      simp only [stickBreaking_succ, ← Finset.mul_sum, ih, Finset.prod_filter, Fin.castSucc_zero,
        Fin.succ_pos, ite_true, Fin.castSucc_succ, Fin.succ_lt_succ_iff, Fin.tail]

/-- The entry with index `i < n` is the fraction `v i` of the sum of the entries from `i` on. -/
lemma stickBreaking_castSucc_eq_mul_sum_Ici (v : Fin n → R) (i : Fin n) :
    stickBreaking v i.castSucc = v i * ∑ l ∈ Finset.Ici i.castSucc, stickBreaking v l := by
  simp [stickBreaking_castSucc, sum_Ici_stickBreaking]

/-- Passing to the next tail sum multiplies by the remainder `1 - v i`. -/
lemma sum_Ici_succ_stickBreaking (v : Fin n → R) (i : Fin n) :
    ∑ l ∈ Finset.Ici i.succ, stickBreaking v l =
      (1 - v i) * ∑ l ∈ Finset.Ici i.castSucc, stickBreaking v l := by
  linear_combination -Fin.sum_Ici_castSucc (stickBreaking v) i -
    stickBreaking_castSucc_eq_mul_sum_Ici v i

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The fraction `v i` is the ratio of the entry with index `i` to the sum of the entries from `i`
on, if no earlier fraction is `1`. -/
lemma stickBreaking_div_sum_Ici {v : Fin n → K} {i : Fin n} (hv : ∀ j < i, v j ≠ 1) :
    stickBreaking v i.castSucc / ∑ l ∈ Finset.Ici i.castSucc, stickBreaking v l = v i := by
  rw [stickBreaking_castSucc_eq_mul_sum_Ici, mul_div_cancel_right₀]
  rw [sum_Ici_stickBreaking, Finset.prod_ne_zero_iff]
  exact fun j hj ↦ sub_ne_zero.mpr (hv j (by simpa using hj)).symm

/-- The stick breaking of the ratios of the entries of a tuple to its tail sums is the tuple divided
by its sum. -/
lemma stickBreaking_div_sum_Ici_eq {t : Fin (n + 1) → K} (ht : ∑ i, t i ≠ 0)
    (h : ∀ i : Fin n, ∑ l ∈ Finset.Ici i.castSucc, t l ≠ 0) :
    stickBreaking (fun i : Fin n ↦ t i.castSucc / ∑ l ∈ Finset.Ici i.castSucc, t l) =
      fun i ↦ t i / ∑ j, t j := by
  refine eq_of_forall_sum_Ici_eq fun i ↦ ?_
  rw [← Finset.sum_div]
  induction i using Fin.induction with
  | zero => simp [Finset.Ici_zero_eq_univ, ht]
  | succ i ih =>
    rw [sum_Ici_succ_stickBreaking, ih, ← mul_div_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (h i),
      Fin.sum_Ici_castSucc, add_sub_cancel_left]

end Field

end TauCeti
