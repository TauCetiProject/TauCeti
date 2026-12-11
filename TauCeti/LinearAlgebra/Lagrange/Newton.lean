/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Newton's form of the interpolating polynomial

Over a field `F`, let `interpolate s v r` be Mathlib's Lagrange interpolant of the values `r` at
the nodes `v`, injective on the finite set of indices `s`. Its coefficient of `X ^ (#s - 1)` is
the *Newton coefficient* (the divided difference of the values) on the nodes of `s`. This file
proves the two facts on which Newton's interpolation formula rests, and the formula itself.

* The divided-difference recurrence: for two distinct indices `i, j ∈ s`, the Newton coefficient
  on `s` is the difference of the Newton coefficients on `s.erase j` and on `s.erase i`, divided
  by `v i - v j`. It is the leading-coefficient part of Mathlib's Neville–Aitken recurrence
  `Lagrange.interpolate_eq_add_interpolate_erase`.
* Adding a node: subtracting from the interpolant on `s` its Newton coefficient times the nodal
  polynomial of `s.erase j` gives the interpolant on `s.erase j`.
* Newton's form: along a sequence of nodes `a : ℕ → F` and values `b : ℕ → F`, the interpolant on
  `a i, …, a (i + n)` is `∑_{k ≤ n} c k * (X - a i) ⋯ (X - a (i + k - 1))`, where `c k` is the
  Newton coefficient on `a i, …, a (i + k)`.

Writing the Newton coefficients as coefficients of Mathlib's interpolant avoids a separate
definition of divided differences; by Mathlib's `Lagrange.coeff_eq_sum` the Newton coefficient on
`s` is `∑ j ∈ s, r j / ∏ l ∈ s.erase j, (v j - v l)`.

## Main results

* `Lagrange.coeff_interpolate_card_sub_one_eq_sub_div`: for `i ≠ j` in `s`,
  `(interpolate s v r).coeff (#s - 1) = ((interpolate (s.erase j) v r).coeff (#s - 2) -
  (interpolate (s.erase i) v r).coeff (#s - 2)) / (v i - v j)`.
* `Lagrange.interpolate_sub_C_coeff_mul_nodal_erase`: for `j ∈ s`,
  `interpolate s v r - C ((interpolate s v r).coeff (#s - 1)) * nodal (s.erase j) v =
  interpolate (s.erase j) v r`.
* `Lagrange.coeff_interpolate_Ico_succ`, `Lagrange.interpolate_Ico_sub_C_coeff_mul_nodal`: the
  two previous results for the consecutive nodes `a i, …, a (i + k + 1)`, removing the first or
  the last node.
* `Lagrange.interpolate_Ico_eq_sum_C_coeff_mul_nodal`: Newton's interpolation formula.

## References

* Prior formalization: [lean-POLY](https://github.com/bjbraams/lean-POLY) by B. J. Braams,
  commit `ee86ee8`, `POLY/Interpolation/Newton.lean`, which proves counterparts of these results
  (`coeff_interpolate_Ico`, `interpolate_sub_nodal_eq` and
  `interpolate_eq_sum_dividedDifference_mul_nodal`, the last two for nodes starting at index `0`)
  for a recursively defined divided difference. This file instead writes the Newton coefficients
  as coefficients of Mathlib's interpolant, and derives the recurrence and the adding-a-node
  identity from Mathlib's Neville–Aitken recurrence and the uniqueness of the interpolant.
* M. Mignotte and D. Stefănescu, *Polynomials: An Algorithmic Approach*, Springer (1999), §1.7.3,
  formula (36) and the remark after it, p. 51.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press (2013), Exercise 5.11, p. 134.
-/

public section

open Finset Polynomial

namespace Lagrange

variable {F ι : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

section Finset

/-- The recurrence of divided differences: for distinct indices `i, j ∈ s` of nodes injective on
`s`, the coefficient of `X ^ (#s - 1)` of the interpolant on `s` is the difference of the
coefficients of `X ^ (#s - 2)` of the interpolants on `s.erase j` and on `s.erase i`, divided by
`v i - v j`. -/
theorem coeff_interpolate_card_sub_one_eq_sub_div (r : ι → F) (hvs : Set.InjOn v s) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (interpolate s v r).coeff (#s - 1) =
      ((interpolate (s.erase j) v r).coeff (#s - 2) -
        (interpolate (s.erase i) v r).coeff (#s - 2)) / (v i - v j) := by
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 2 :=
    ⟨#s - 2, by have := one_lt_card.2 ⟨i, hi, j, hj, hij⟩; omega⟩
  have hv : v i - v j ≠ 0 := sub_ne_zero.2 fun h ↦ hij (hvs hi hj h)
  have hv' : v j - v i ≠ 0 := sub_ne_zero.2 fun h ↦ hij (hvs hi hj h.symm)
  -- Both interpolants on `k + 1` nodes have no coefficient of `X ^ (k + 1)`.
  have hlt {l : ι} (hl : l ∈ s) : (interpolate (s.erase l) v r).coeff (k + 1) = 0 :=
    coeff_eq_zero_of_degree_lt <| by
      simpa [hk] using degree_interpolate_erase_lt r hvs hl
  -- Take the coefficient of `X ^ (k + 1)` in Mathlib's Neville–Aitken recurrence.
  rw [interpolate_eq_add_interpolate_erase r hvs hi hj hij, hk,
    show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
  simp only [basisDivisor, coeff_add, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_sub_C,
    hlt hi, hlt hj]
  field_simp
  ring

/-- Adding a node: for `j ∈ s` and nodes injective on `s`, the interpolant on `s` minus its
coefficient of `X ^ (#s - 1)` times the nodal polynomial of `s.erase j` is the interpolant on
`s.erase j`. -/
theorem interpolate_sub_C_coeff_mul_nodal_erase (r : ι → F) (hvs : Set.InjOn v s) {j : ι}
    (hj : j ∈ s) :
    interpolate s v r - C ((interpolate s v r).coeff (#s - 1)) * nodal (s.erase j) v =
      interpolate (s.erase j) v r := by
  have hs : 0 < #s := card_pos.2 ⟨j, hj⟩
  refine eq_interpolate_of_eval_eq r (hvs.mono (coe_subset.2 (erase_subset j s)))
    ((degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_) fun l hl ↦ ?_
  · rw [card_erase_of_mem hj] at hm
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hm
    · -- The coefficient of `X ^ (#s - 1)` cancels, since the nodal polynomial is monic.
      have hN := (nodal_monic (s := s.erase j) (v := v)).coeff_natDegree
      rw [natDegree_nodal, card_erase_of_mem hj] at hN
      rw [hN, mul_one, sub_self]
    · -- Above `X ^ (#s - 1)` both terms vanish for degree reasons.
      have hP : (interpolate s v r).coeff m = 0 := coeff_eq_zero_of_degree_lt
        ((degree_interpolate_lt r hvs).trans_le (by exact_mod_cast (by omega : #s ≤ m)))
      have hN : (nodal (s.erase j) v).coeff m = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_nodal, card_erase_of_mem hj]; omega)
      rw [hP, hN, mul_zero, sub_zero]
  · rw [eval_sub, eval_mul, eval_nodal_at_node hl, mul_zero, sub_zero,
      eval_interpolate_at_node r hvs (mem_of_mem_erase hl)]

end Finset

section Ico

/-- The recurrence of the Newton coefficients: on distinct nodes `a i, …, a (i + k + 1)`, the
coefficient of `X ^ (k + 1)` of the interpolant is the coefficient of `X ^ k` of the interpolant
on `a (i + 1), …, a (i + k + 1)` minus that of the interpolant on `a i, …, a (i + k)`, divided by
`a (i + k + 1) - a i`. -/
theorem coeff_interpolate_Ico_succ (a b : ℕ → F) (i k : ℕ)
    (ha : Set.InjOn a (Ico i (i + k + 2))) :
    (interpolate (Ico i (i + k + 2)) a b).coeff (k + 1) =
      ((interpolate (Ico (i + 1) (i + k + 2)) a b).coeff k -
        (interpolate (Ico i (i + k + 1)) a b).coeff k) / (a (i + k + 1) - a i) := by
  have h := coeff_interpolate_card_sub_one_eq_sub_div b ha (i := i + k + 1) (j := i)
    (mem_Ico.2 ⟨by omega, by omega⟩) (mem_Ico.2 ⟨le_rfl, by omega⟩) (by omega)
  rwa [← Nat.Ico_succ_left_eq_erase_Ico, show (Ico i (i + k + 2)).erase (i + k + 1) =
      Ico i (i + k + 1) by rw [Nat.Ico_succ_right_eq_insert_Ico (by omega),
        erase_insert right_notMem_Ico], Nat.card_Ico,
    show i + k + 2 - i - 1 = k + 1 by omega, show i + k + 2 - i - 2 = k by omega] at h

/-- Adding a node: on distinct nodes `a i, …, a (i + n + 1)`, the interpolant on all of them minus
`c * (X - a i) ⋯ (X - a (i + n))`, with `c` its coefficient of `X ^ (n + 1)`, is the interpolant
on `a i, …, a (i + n)`. -/
theorem interpolate_Ico_sub_C_coeff_mul_nodal (a b : ℕ → F) (i n : ℕ)
    (ha : Set.InjOn a (Ico i (i + n + 2))) :
    interpolate (Ico i (i + n + 2)) a b -
        C ((interpolate (Ico i (i + n + 2)) a b).coeff (n + 1)) * nodal (Ico i (i + n + 1)) a =
      interpolate (Ico i (i + n + 1)) a b := by
  have h := interpolate_sub_C_coeff_mul_nodal_erase b ha (j := i + n + 1)
    (mem_Ico.2 ⟨by omega, by omega⟩)
  rwa [show (Ico i (i + n + 2)).erase (i + n + 1) = Ico i (i + n + 1) by
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), erase_insert right_notMem_Ico],
    Nat.card_Ico, show i + n + 2 - i - 1 = n + 1 by omega] at h

/-- Newton's interpolation formula: on distinct nodes `a i, …, a (i + n)`, the interpolant is
`∑_{k ≤ n} c k * (X - a i) ⋯ (X - a (i + k - 1))`, where `c k` is the coefficient of `X ^ k` of
the interpolant on `a i, …, a (i + k)`. -/
theorem interpolate_Ico_eq_sum_C_coeff_mul_nodal (a b : ℕ → F) (i n : ℕ)
    (ha : Set.InjOn a (Ico i (i + n + 1))) :
    interpolate (Ico i (i + n + 1)) a b =
      ∑ k ∈ range (n + 1),
        C ((interpolate (Ico i (i + k + 1)) a b).coeff k) * nodal (Ico i (i + k)) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1) + 1 = i + n + 2 by omega] at ha ⊢
    rw [sum_range_succ, ← ih (ha.mono (coe_subset.2 (Ico_subset_Ico_right (by omega)))),
      show i + (n + 1) + 1 = i + n + 2 by omega, ← add_assoc,
      ← interpolate_Ico_sub_C_coeff_mul_nodal a b i n ha, sub_add_cancel]

end Ico

end Lagrange
