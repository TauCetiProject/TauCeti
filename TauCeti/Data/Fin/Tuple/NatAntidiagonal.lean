/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finsupp.Weight
import TauCeti.Logic.Function.Update

/-!
# Antidiagonal tuples as degree-bounded exponent vectors

A tuple of length `d + 1` summing to `k` is determined by its last `d` entries, whose sum is
at most `k`: the first entry is `k` minus that sum. This file records the splitting of the sum
and the resulting equivalence between `Finset.Nat.antidiagonalTuple (d + 1) k` and the exponent
vectors in `d` variables of degree at most `k`.

## Main results

* `Finset.Nat.head_add_sum_tail_eq_of_mem_antidiagonalTuple`: the first entry plus the sum of
  the remaining entries is `k`.
* `Finset.Nat.antidiagonalTupleEquivDegreeLE`: antidiagonal tuples of length `d + 1` are
  equivalent to degree-at-most-`k` exponent vectors in `d` variables, by dropping the first entry.
* `Finset.Nat.update_update_sub_one_add_one_mem_antidiagonalTuple`: moving one unit between two
  entries of an antidiagonal tuple gives an antidiagonal tuple with the same sum.
-/

public section

open Finset Function

namespace Finset.Nat

/-- The entries of a tuple in `antidiagonalTuple (d + 1) k`, split into the first entry
and the remaining ones, sum to `k`. -/
theorem head_add_sum_tail_eq_of_mem_antidiagonalTuple {d k : ℕ} {x : Fin (d + 1) → ℕ}
    (hx : x ∈ antidiagonalTuple (d + 1) k) : x 0 + ∑ i : Fin d, x i.succ = k := by
  rwa [mem_antidiagonalTuple, Fin.sum_univ_succ] at hx

/-- Tuples of length `d + 1` summing to `k` correspond to exponent vectors in `d` variables
of degree at most `k`, by forgetting the first entry, which the sum determines. -/
noncomputable def antidiagonalTupleEquivDegreeLE (d k : ℕ) :
    antidiagonalTuple (d + 1) k ≃ {s : Fin d →₀ ℕ // s.degree ≤ k} where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm (Fin.tail α.val), by
    have h := head_add_sum_tail_eq_of_mem_antidiagonalTuple α.property
    simpa [Finsupp.degree_eq_sum, Fin.tail_def] using (by omega : ∑ i : Fin d, α.val i.succ ≤ k)⟩
  invFun s := ⟨Fin.cons (k - s.val.degree) s.val, by
    rw [mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ← Finsupp.degree_eq_sum]
    exact Nat.sub_add_cancel s.property⟩
  left_inv α := by
    apply Subtype.ext
    have h := head_add_sum_tail_eq_of_mem_antidiagonalTuple α.property
    simp only [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm, Fin.tail_def,
      show k - ∑ i : Fin d, α.val i.succ = α.val 0 by omega]
    exact Fin.cons_self_tail α.val
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [Fin.tail_def]

/-- The exponent vector attached to an antidiagonal tuple has the tuple's last `d` entries
as its coordinates. -/
@[simp]
theorem antidiagonalTupleEquivDegreeLE_apply_coe {d k : ℕ} (α : antidiagonalTuple (d + 1) k)
    (i : Fin d) : (antidiagonalTupleEquivDegreeLE d k α).val i = α.val i.succ := by
  simp [antidiagonalTupleEquivDegreeLE, Fin.tail_def]

/-- The antidiagonal tuple attached to an exponent vector of degree at most `k` has first entry
`k` minus the degree, followed by the coordinates of the vector. -/
@[simp]
theorem antidiagonalTupleEquivDegreeLE_symm_apply_coe {d k : ℕ}
    (s : {s : Fin d →₀ ℕ // s.degree ≤ k}) :
    ((antidiagonalTupleEquivDegreeLE d k).symm s).val = Fin.cons (k - s.val.degree) s.val := by
  simp [antidiagonalTupleEquivDegreeLE]

/-- Moving one unit from a positive entry `a` of a tuple in `antidiagonalTuple d k` to another
entry `b ≠ a` gives a tuple in `antidiagonalTuple d k`. -/
theorem update_update_sub_one_add_one_mem_antidiagonalTuple {d k : ℕ} {x : Fin d → ℕ}
    (hx : x ∈ antidiagonalTuple d k) {a b : Fin d} (hab : a ≠ b) (ha : 0 < x a) :
    update (update x a (x a - 1)) b (x b + 1) ∈ antidiagonalTuple d k := by
  rw [mem_antidiagonalTuple] at hx ⊢
  have := congrArg (fun f : Fin d → ℕ ↦ ∑ i, f i) (update_update_sub_one_add_one_add_single hab ha)
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true] at this
  omega

end Finset.Nat
