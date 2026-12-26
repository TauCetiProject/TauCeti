/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.Order.Pi
import TauCeti.Logic.Function.Update

/-!
# Antidiagonal tuples as degree-bounded exponent vectors

A tuple of length `d + 1` summing to `k` is determined by its last `d` entries, whose sum is
at most `k`: the first entry is `k` minus that sum. This file records the splitting of the sum
and the resulting equivalence between `Finset.Nat.antidiagonalTuple (d + 1) k` and the exponent
vectors in `d` variables of degree at most `k`. It also bounds the number of antidiagonal tuples
and shows that every tuple with sum at least `k` dominates one with sum exactly `k`.

## Main results

* `Finset.Nat.head_add_sum_tail_eq_of_mem_antidiagonalTuple`: the first entry plus the sum of
  the remaining entries is `k`.
* `Finset.Nat.antidiagonalTupleEquivDegreeLE`: antidiagonal tuples of length `d + 1` are
  equivalent to degree-at-most-`k` exponent vectors in `d` variables, by dropping the first entry.
* `Finset.Nat.exists_mem_antidiagonalTuple_le`: a tuple with sum at least `k` lies above some
  tuple with sum `k`.
* `Finset.Nat.card_antidiagonalTuple_le`: there are at most `(k + 1) ^ (s - 1)` tuples of length
  `s` summing to `k`.
* `Finset.Nat.update_update_sub_one_add_one_mem_antidiagonalTuple`: moving one unit between two
  entries of an antidiagonal tuple gives an antidiagonal tuple with the same sum.
* `Finset.Nat.map_addRightEmbedding_single_antidiagonalTuple`: adding `r` to one entry maps the
  tuples summing to `k` onto the tuples summing to `k + r` in which that entry is at least `r`.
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

/-- A tuple `f` whose entries sum to at least `k` lies above some tuple whose entries sum to
exactly `k`. -/
theorem exists_mem_antidiagonalTuple_le {s k : ℕ} (f : Fin s → ℕ) (hk : k ≤ ∑ j, f j) :
    ∃ e ∈ antidiagonalTuple s k, e ≤ f := by
  induction s generalizing k with
  | zero => exact ⟨0, by simp [mem_antidiagonalTuple] at hk ⊢; omega, fun _ ↦ Nat.zero_le _⟩
  | succ s ih =>
    rw [Fin.sum_univ_succ] at hk
    by_cases hks : k ≤ ∑ j : Fin s, f j.succ
    · obtain ⟨e, he, hle⟩ := ih (fun j ↦ f j.succ) hks
      refine ⟨Fin.cons 0 e, ?_, fun j ↦ Fin.cases (by simp) (fun j ↦ by simpa using hle j) j⟩
      simpa [mem_antidiagonalTuple, Fin.sum_univ_succ] using he
    · refine ⟨Fin.cons (k - ∑ j : Fin s, f j.succ) (fun j ↦ f j.succ), ?_,
        fun j ↦ Fin.cases (by simp; omega) (fun j ↦ by simp) j⟩
      simp only [mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega

/-- There are at most `(k + 1) ^ (s - 1)` tuples `e : Fin s → ℕ` with `∑ⱼ eⱼ = k`: all but the
first entry range over `0, …, k`, and they determine the first. -/
theorem card_antidiagonalTuple_le (s k : ℕ) : #(antidiagonalTuple s k) ≤ (k + 1) ^ (s - 1) := by
  cases s with
  | zero => simpa using card_le_one_of_subsingleton _
  | succ s =>
    rw [Nat.add_sub_cancel, ← card_range (k + 1), ← Fintype.card_piFinset_const]
    refine card_le_card_of_injOn Fin.tail (fun e he ↦ ?_) fun e he e' he' hee' ↦ ?_
    · rw [mem_coe, mem_antidiagonalTuple] at he
      simp only [mem_coe, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      intro j
      rw [← he]
      exact single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (mem_univ j.succ)
    · refine congrArg Subtype.val <| (antidiagonalTupleEquivDegreeLE s k).injective
        (a₁ := ⟨e, he⟩) (a₂ := ⟨e', he'⟩) <| Subtype.ext <| Finsupp.ext fun j ↦ ?_
      simpa [Fin.tail_def] using congrFun hee' j

/-- Moving one unit from a positive entry `a` of a tuple in `antidiagonalTuple d k` to another
entry `b ≠ a` gives a tuple in `antidiagonalTuple d k`. -/
theorem update_update_sub_one_add_one_mem_antidiagonalTuple {d k : ℕ} {x : Fin d → ℕ}
    (hx : x ∈ antidiagonalTuple d k) {a b : Fin d} (hab : a ≠ b) (ha : 0 < x a) :
    update (update x a (x a - 1)) b (x b + 1) ∈ antidiagonalTuple d k := by
  rw [mem_antidiagonalTuple] at hx ⊢
  have := congrArg (fun f : Fin d → ℕ ↦ ∑ i, f i) (update_update_sub_one_add_one_add_single hab ha)
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true] at this
  omega

/-- Adding `r` to one entry of a tuple raises its sum by `r`: `x + Pi.single a r` lies in
`antidiagonalTuple d (k + r)` exactly when `x` lies in `antidiagonalTuple d k`. -/
@[simp]
theorem add_single_mem_antidiagonalTuple_iff {d k r : ℕ} {x : Fin d → ℕ} {a : Fin d} :
    x + Pi.single a r ∈ antidiagonalTuple d (k + r) ↔ x ∈ antidiagonalTuple d k := by
  simp [mem_antidiagonalTuple, sum_add_distrib]

/-- Adding `r` to the entry `a` maps `antidiagonalTuple d k` onto the tuples of
`antidiagonalTuple d (k + r)` whose entry `a` is at least `r`. -/
theorem map_addRightEmbedding_single_antidiagonalTuple (d k r : ℕ) (a : Fin d) :
    (antidiagonalTuple d k).map (addRightEmbedding (Pi.single a r)) =
      {x ∈ antidiagonalTuple d (k + r) | r ≤ x a} := by
  ext x
  simp only [mem_map, addRightEmbedding_apply, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨add_single_mem_antidiagonalTuple_iff.2 hy, by simp⟩
  · rintro ⟨hx, hr⟩
    have h : x - Pi.single a r + Pi.single a r = x :=
      tsub_add_cancel_of_le (Pi.single_le_iff.2 hr)
    exact ⟨_, add_single_mem_antidiagonalTuple_iff.1 (by rwa [h]), h⟩

end Finset.Nat
