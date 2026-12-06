/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the elements of a set of indices below a bound

For a set `S` of indices of `Fin n` and a natural number `j`, the number `#{s ∈ S | s.val < j}` of
elements of `S` with value below `j` grows with `j`: by `1` at each element of `S`, by at most
`m - j` from `j` to `m`, and by exactly `m - j` when `S` contains every index in between.

Comparing these counts compares tuples of booleans: among the boolean tuples with a given number
of `true` entries, the monotone one has the fewest `true` entries below every bound, and every
tuple doing as well is monotone.

## Main results

* `Finset.card_filter_castSucc_lt_succ`: counting the elements of `S` below `i.succ` rather than
  `i.castSucc` adds `1` exactly when `i ∈ S`.
* `Finset.card_filter_val_lt_le`: at most `j` elements of `S` have value below `j`.
* `Finset.card_filter_val_lt_of_le`: below a bound `j ≥ n`, the count is the cardinality of `S`.
* `Finset.card_filter_val_lt_add_one`: counting below `k + 1` rather than `k` adds `1` exactly when
  `k ∈ S`.
* `Finset.card_filter_val_lt_mono`: the count grows with the bound.
* `Finset.card_filter_val_lt_le_add`: from `j` to `m` the count grows by at most `m - j`.
* `Finset.card_filter_val_lt_eq_add`: it grows by exactly `m - j` when `S` contains every index
  with value from `j` to `m`.
* `Fin.monotone_of_card_filter_val_lt_le`: a boolean tuple with at least as many `true` entries as
  a monotone one, and at most as many below every bound, is monotone.
-/

public section

open Finset

namespace Finset

/-- Counting the elements of `S` below `i.succ` adds `1` to those below `i.castSucc` when
`i ∈ S`. -/
theorem card_filter_castSucc_lt_succ {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    #{s ∈ S | s.castSucc < i.succ} =
      #{s ∈ S | s.castSucc < i.castSucc} + if i ∈ S then 1 else 0 := by
  have h : ({s ∈ S | s.castSucc < i.succ} : Finset (Fin n)) =
      {s ∈ S | s.castSucc < i.castSucc} ∪ {s ∈ S | s = i} := by
    ext s
    simp only [mem_filter, mem_union, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
      le_iff_lt_or_eq]
    tauto
  rw [h, card_union_of_disjoint (disjoint_filter.mpr fun s _ h h' ↦ by simp [h'] at h)]
  split_ifs with hi <;> simp [filter_eq', hi]

/-- At most `j` elements of a set of indices have value below `j`. -/
theorem card_filter_val_lt_le {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : #{s ∈ S | s.val < j} ≤ j :=
  calc #{s ∈ S | s.val < j} ≤ #{s : Fin n | s.val < j} :=
        card_le_card (filter_subset_filter _ (subset_univ S))
    _ = min n j := Fin.card_filter_val_lt
    _ ≤ j := min_le_right n j

/-- Below a bound `j ≥ n`, the number of elements of `S` with value below `j` is the cardinality of
`S`. -/
@[simp]
theorem card_filter_val_lt_of_le {n : ℕ} (S : Finset (Fin n)) {j : ℕ} (hj : n ≤ j) :
    #{s ∈ S | s.val < j} = #S :=
  congrArg card (filter_true_of_mem fun s _ => s.isLt.trans_le hj)

/-- Counting the elements of `S` with value below `k + 1` rather than `k` adds `1` exactly when
`k ∈ S`. -/
theorem card_filter_val_lt_add_one {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    #{s ∈ S | s.val < (k : ℕ) + 1} = #{s ∈ S | s.val < (k : ℕ)} + if k ∈ S then 1 else 0 := by
  have h : #{s ∈ S | s.val < (k : ℕ) + 1} = #{s ∈ S | s.castSucc < k.succ} := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have h' : #{s ∈ S | s.val < (k : ℕ)} = #{s ∈ S | s.castSucc < k.castSucc} := by
    simp only [Fin.lt_def, Fin.val_castSucc]
  rw [h, h', card_filter_castSucc_lt_succ]

/-- The number of elements of `S` with value below `j` grows with `j`. -/
theorem card_filter_val_lt_mono {n : ℕ} (S : Finset (Fin n)) :
    Monotone fun j : ℕ => #{s ∈ S | s.val < j} :=
  fun _ _ h => card_le_card fun s hs => by
    simp only [mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le h⟩

/-- From `j` to `m` the number of elements of `S` with value below the bound grows by at most
`m - j`. -/
theorem card_filter_val_lt_le_add {n : ℕ} (S : Finset (Fin n)) (j m : ℕ) :
    #{s ∈ S | s.val < m} ≤ #{s ∈ S | s.val < j} + (m - j) := by
  calc #{s ∈ S | s.val < m}
      ≤ #({s ∈ S | s.val < j} ∪ ({s : Fin n | s.val ∈ Ico j m} : Finset (Fin n))) :=
        card_le_card fun s hs => by
          rw [mem_filter] at hs
          rw [mem_union, mem_filter, mem_filter, mem_Ico]
          by_cases hsj : s.val < j
          · exact Or.inl ⟨hs.1, hsj⟩
          · exact Or.inr ⟨mem_univ s, by omega, hs.2⟩
    _ ≤ #{s ∈ S | s.val < j} + #{s : Fin n | s.val ∈ Ico j m} := card_union_le _ _
    _ ≤ #{s ∈ S | s.val < j} + (m - j) :=
        Nat.add_le_add_left ((card_le_card_of_injOn Fin.val (fun s hs => (mem_filter.1 hs).2)
          Fin.val_injective.injOn).trans (Nat.card_Ico j m).le) _

/-- When `S` contains every index with value from `j` to `m ≤ n`, the number of its elements with
value below the bound grows by exactly `m - j` from `j` to `m`. -/
theorem card_filter_val_lt_eq_add {n : ℕ} (S : Finset (Fin n)) {j m : ℕ} (hjm : j ≤ m)
    (hm : m ≤ n) (hS : ∀ s : Fin n, j ≤ s.val → s.val < m → s ∈ S) :
    #{s ∈ S | s.val < m} = #{s ∈ S | s.val < j} + (m - j) := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have h := card_filter_val_lt_add_one S ⟨m, hm⟩
    simp only [hS ⟨m, hm⟩ hjm (Nat.lt_succ_self m), ↓reduceIte] at h
    have := ih (by omega) fun s hs hsm => hS s hs (by omega)
    omega

end Finset

namespace Fin

/-- A tuple `y` of booleans is monotone if it has at least as many `true` entries as a monotone
tuple `z` and, below every bound `j`, at most as many: among the tuples with a given number of
`true` entries, the monotone one has the fewest below every bound. -/
theorem monotone_of_card_filter_val_lt_le {n : ℕ} {y z : Fin n → Bool} (hz : Monotone z)
    (h : ∀ j : ℕ, #{s ∈ ({k | y k = true} : Finset (Fin n)) | s.val < j} ≤
      #{s ∈ ({k | z k = true} : Finset (Fin n)) | s.val < j})
    (hn : #({k | z k = true} : Finset (Fin n)) ≤ #({k | y k = true} : Finset (Fin n))) :
    Monotone y := by
  have hstep (x : Fin n → Bool) (k : Fin n) :
      #{s ∈ ({l | x l = true} : Finset (Fin n)) | s.val < (k : ℕ) + 1} =
        #{s ∈ ({l | x l = true} : Finset (Fin n)) | s.val < (k : ℕ)} + (x k).toNat := by
    rw [card_filter_val_lt_add_one]
    cases hk : x k <;> simp [hk]
  intro a b hab
  refine Bool.le_iff_imp.2 fun ha => ?_
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; simp [ha] at hb)
  cases hzb : z b
  · -- `z` has no `true` entry up to `b`, while `y` has one at `a`.
    have hz0 : #{s ∈ ({k | z k = true} : Finset (Fin n)) | s.val < (b : ℕ) + 1} = 0 :=
      card_eq_zero.2 <| filter_eq_empty_iff.2 fun l hl hlb => by
        have := Bool.le_iff_imp.1 (hz (show l ≤ b from Fin.le_iff_val_le_val.2 (by omega)))
          (mem_filter.1 hl).2
        simp [hzb] at this
    have hya := hstep y a
    have hmono : _ ≤ _ := card_filter_val_lt_mono {k | y k = true}
      (show (a : ℕ) + 1 ≤ b + 1 by omega)
    have := h ((b : ℕ) + 1)
    simp only [ha, Bool.toNat_true] at hya hmono
    omega
  · -- `z` is `true` from `b` on, while `y` is `false` at `b`.
    have hzn := card_filter_val_lt_eq_add {k | z k = true} (le_of_lt b.isLt) le_rfl
      fun l hl _ =>
        mem_filter.2 ⟨mem_univ l, Bool.le_iff_imp.1 (hz (Fin.le_iff_val_le_val.2 hl)) hzb⟩
    have hyn := card_filter_val_lt_le_add {k | y k = true} ((b : ℕ) + 1) n
    have hyb := hstep y b
    have := h (b : ℕ)
    rw [card_filter_val_lt_of_le _ le_rfl] at hzn hyn
    simp only [hb, Bool.toNat_false] at hyb
    omega

end Fin
