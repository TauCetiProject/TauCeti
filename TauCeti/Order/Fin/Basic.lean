/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Set.Basic

import Mathlib.Order.Fin.InsertNth

/-!
# Order characterizations on `Fin`

This file characterizes elements of `Fin (k + 1)` by how they sit relative to the embedded indices
`i'.castSucc` (`i' : Fin k`), records the Galois connections between codegeneracy
(`Fin.predAbove`) and coface (`Fin.succAbove`) maps, provides monotonicity lemmas for `Fin.snoc`,
and records that the embedded indices `Fin.castLE` form an initial segment.

## Main results

* `Fin.succ_eq_or_castSucc_eq_iff_forall_le`: an index `j : Fin (k + 1)` equals `i.succ` or
  `i.castSucc` if and only if `i` lies weakly above every `i'` with `i'.castSucc < j` and weakly
  below every `i'` with `j ≤ i'.castSucc`.
* `Fin.eq_iff_forall_castSucc_lt_and_le`: two indices `r, j : Fin (k + 1)` are equal if and only
  if they determine the same order cut on the embedded indices `i'.castSucc` (`i' : Fin k`).
* `Fin.galoisConnection_predAbove_castSucc_succAbove`: `i.predAbove ⊣ i.castSucc.succAbove`.
* `Fin.galoisConnection_succ_succAbove_predAbove`: `i.succ.succAbove ⊣ i.predAbove`.
* `Fin.eq_of_predAbove_eq`: two different codegeneracies `i.predAbove` and `j.predAbove` are jointly
  injective.
* `Fin.monotone_snoc`, `Fin.strictMono_snoc`: appending a coordinate above (resp. strictly above)
  all previous coordinates preserves monotonicity (resp. strict monotonicity).
* `Fin.strictMono_of_forall_mem_Ioo`: a tuple separated by a sequence, `a k < w k < a (k + 1)`,
  is strictly increasing.
* `StrictMono.zero_lt_last`: the first value of a strictly increasing finite sequence is less
  than its last value when there are at least two indices.
* `Monotone.Icc_castSucc_succ_subset`: every consecutive interval of a monotone finite sequence
  lies in the interval between its first and last values.
* `Monotone.succ_mem_Icc_of_lt`: the right endpoint of an earlier interval lies between its
  left endpoint and any upper bound for the left endpoint of a later interval.
* `Monotone.eq_apply_zero_of_zero_eq_last`: a monotone finite sequence with equal first and last
  values is constant.
* `Monotone.comp_add_val`: finitely many consecutive terms of a monotone sequence are monotone.
* `Fin.isLowerSet_range_castLE`: the image of `Fin.castLE` is an initial segment.
* `Fin.isLowerSet_iff_exists_eq_setOf_val_lt`: the lower sets of `Fin n` are the initial
  segments `{i | i < m}`.
* `Fin.exists_forall_iff_val_lt`: a property of the elements of `Fin n` which passes to smaller
  elements holds exactly below some `k : Fin (n + 1)`.
* `Fin.exists_lt_iff`: existential quantification over indices of `Fin n` strictly below `t`
  coincides with existential quantification over natural numbers strictly below `t.val`.
* `Fin.val_succAbove_castSucc_add_two`: skipping the last but one index `m + 1` of `Fin (m + 3)` and
  then adding two is skipping the index `1` after passing to the successor.
-/

public section

open Set

namespace Fin

/-- An index `j : Fin (k + 1)` equals `i.succ` or `i.castSucc` if and only if `i` lies weakly
above every `i' : Fin k` with `i'.castSucc < j` and weakly below every `i' : Fin k` with
`j ≤ i'.castSucc`. -/
theorem succ_eq_or_castSucc_eq_iff_forall_le {k : ℕ} {i : Fin k} {j : Fin (k + 1)} :
    (i.succ = j ∨ i.castSucc = j) ↔
      (∀ i' : Fin k, i'.castSucc < j → i' ≤ i) ∧
        ∀ i' : Fin k, j ≤ i'.castSucc → i ≤ i' := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨fun i' hi' ↦ castSucc_lt_succ_iff.mp hi',
        fun i' hi' ↦ castSucc_le_castSucc_iff.mp (i.castSucc_lt_succ.le.trans hi')⟩
    · exact ⟨fun i' hi' ↦ (castSucc_lt_castSucc_iff.mp hi').le,
        fun i' hi' ↦ castSucc_le_castSucc_iff.mp hi'⟩
  · rintro ⟨hlow, hhigh⟩
    rcases lt_trichotomy i.castSucc j with hij | hij | hij
    · have hij_val : i.val + 1 ≤ j.val := Nat.succ_le_of_lt (by simpa using lt_def.mp hij)
      rcases eq_or_lt_of_le hij_val with heq | hlt
      · exact Or.inl (eq_of_val_eq heq)
      · exfalso
        let i' : Fin k := ⟨i.val + 1, by omega⟩
        exact Nat.not_succ_le_self i.val (le_def.mp (hlow i' (lt_def.mpr hlt)))
    · exact Or.inr hij
    · exfalso
      let i' : Fin k := ⟨j.val, by omega⟩
      exact (not_le_of_gt hij) (castSucc_le_castSucc_iff.mpr (hhigh i' le_rfl))

/-- Two indices `r, j : Fin (k + 1)` are equal if and only if every `i' : Fin k` with
`i'.castSucc < j` satisfies `i'.castSucc < r` and every `i' : Fin k` with `j ≤ i'.castSucc`
satisfies `r ≤ i'.castSucc`. -/
theorem eq_iff_forall_castSucc_lt_and_le {k : ℕ} {r j : Fin (k + 1)} :
    r = j ↔
      (∀ i' : Fin k, i'.castSucc < j → i'.castSucc < r) ∧
        ∀ i' : Fin k, j ≤ i'.castSucc → r ≤ i'.castSucc := by
  constructor
  · rintro rfl
    exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  · rintro ⟨hlow, hhigh⟩
    refine le_antisymm ?_ ?_
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      let i' : Fin k := ⟨j.val, by omega⟩
      exact (not_le_of_gt hlt) (hhigh i' le_rfl)
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      let i' : Fin k := ⟨r.val, by omega⟩
      exact (lt_irrefl r) (hlow i' hlt)

/-- For `i : Fin (n + 1)`, the codegeneracy map `i.predAbove` is left adjoint to the coface map
`i.castSucc.succAbove`. -/
theorem galoisConnection_predAbove_castSucc_succAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisConnection i.predAbove i.castSucc.succAbove := by
  refine GaloisConnection.monotone_intro (Fin.succAboveOrderEmb i.castSucc).monotone
    (Fin.predAbove_right_monotone i) (fun y ↦ ?_) fun x ↦ ?_
  · by_cases hy : y = i.castSucc
    · subst hy
      rw [Fin.predAbove_of_le_castSucc i i.castSucc le_rfl, Fin.castPred_castSucc,
        Fin.succAbove_castSucc_self]
      exact Fin.castSucc_le_succ i
    · rw [Fin.succAbove_predAbove hy]
  · rw [Fin.predAbove_succAbove]

/-- For `i : Fin (n + 1)`, the coface map `i.succ.succAbove` is left adjoint to the codegeneracy
map `i.predAbove`. -/
theorem galoisConnection_succ_succAbove_predAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisConnection i.succ.succAbove i.predAbove := by
  intro x y
  have h := (galoisConnection_predAbove_castSucc_succAbove i.rev).dual
    (OrderDual.toDual x.rev) (OrderDual.toDual y.rev)
  simp only [Function.comp_apply, OrderDual.ofDual_toDual, OrderDual.toDual_le_toDual] at h
  rw [← Fin.rev_le_rev, Fin.rev_succAbove, Fin.rev_succ, h, ← Fin.rev_predAbove, Fin.rev_le_rev]

/-- Two different codegeneracies `i.predAbove` and `j.predAbove` are jointly injective: the only
elements identified by `i.predAbove` are `i.castSucc` and `i.succ`. -/
theorem eq_of_predAbove_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a b : Fin (n + 1)}
    (hi : i.predAbove a = i.predAbove b) (hj : j.predAbove a = j.predAbove b) : a = b := by
  -- The smaller of two different elements identified by `k.predAbove` is `k.castSucc`.
  have key (k : Fin n) {a b : Fin (n + 1)} (hab : a < b) (hk : k.predAbove a = k.predAbove b) :
      a = k.castSucc := by
    by_contra ha
    by_cases hb : b = k.castSucc
    · have hbk : b < k.succ := hb ▸ k.castSucc_lt_succ
      exact hab.ne (by rw [← succ_succAbove_predAbove (hab.trans hbk).ne, hk,
        succ_succAbove_predAbove hbk.ne])
    · exact hab.ne (by rw [← succAbove_predAbove ha, hk, succAbove_predAbove hb])
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (castSucc_injective n ((key i h hi).symm.trans (key j h hj))) hij
  · exact h
  · exact absurd (castSucc_injective n ((key i h hi.symm).symm.trans (key j h hj.symm))) hij

/-- Appending a coordinate that bounds all previous coordinates preserves monotonicity. -/
theorem monotone_snoc {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α} {a : α}
    (hf : Monotone f) (ha : ∀ i, f i ≤ a) :
    Monotone (Fin.snoc (α := fun _ => α) f a) := by
  cases n with
  | zero => rw [Fin.monotone_iff_le_succ]; exact fun i => Fin.elim0 i
  | succ m =>
    rw [← Fin.insertNth_last']
    exact Fin.insertNth_last_monotone hf a (ha (Fin.last m))

/-- Appending a coordinate strictly above all previous coordinates preserves strict
monotonicity. -/
theorem strictMono_snoc {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α} {a : α}
    (hf : StrictMono f) (ha : ∀ i, f i < a) :
    StrictMono (Fin.snoc (α := fun _ => α) f a) := by
  cases n with
  | zero => rw [Fin.strictMono_iff_lt_succ]; exact fun i => Fin.elim0 i
  | succ m =>
    rw [← Fin.insertNth_last']
    exact Fin.strictMono_insertNth_last hf a (ha (Fin.last m))

/-- A tuple `w` separated by a `ℤ`-indexed sequence `a`, in the sense that
`a k < w k < a (k + 1)` for every index `k`, is strictly increasing. -/
theorem strictMono_of_forall_mem_Ioo {α : Type*} [Preorder α] {n : ℕ} {w : Fin n → α}
    {a : ℤ → α} (h : ∀ k : Fin n, w k ∈ Ioo (a k) (a ((k : ℕ) + 1))) : StrictMono w := by
  obtain _ | n := n
  · exact fun i ↦ i.elim0
  · exact strictMono_iff_lt_succ.2 fun i ↦
      ((h i.castSucc).2.trans_le (le_of_eq (by simp))).trans (h i.succ).1

/-- The image of `Fin.castLE` is an initial segment of `Fin l`. -/
theorem isLowerSet_range_castLE {k l : ℕ} (h : k ≤ l) :
    IsLowerSet (Set.range (castLE h)) := by
  rw [range_castLE]
  exact fun _ _ hab hb ↦ lt_of_le_of_lt (le_iff_val_le_val.mp hab) hb

/-- The lower sets of `Fin n` are the initial segments `{i | i < m}`, for `m : ℕ`. -/
theorem isLowerSet_iff_exists_eq_setOf_val_lt {n : ℕ} {s : Set (Fin n)} :
    IsLowerSet s ↔ ∃ m : ℕ, s = {i : Fin n | (i : ℕ) < m} := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · rcases hs.eq_univ_or_Iio with rfl | ⟨a, rfl⟩
    · exact ⟨n, by ext i; simp⟩
    · exact ⟨a, by ext i; simp⟩
  · rintro ⟨m, rfl⟩ i j hji hi
    exact (le_def.1 hji).trans_lt hi

/-- A property of the elements of `Fin n` which passes to smaller elements holds exactly below some
`k : Fin (n + 1)`. -/
theorem exists_forall_iff_val_lt {n : ℕ} {Q : Fin n → Prop}
    (hQ : ∀ ⦃i j⦄, i ≤ j → Q j → Q i) :
    ∃ k : Fin (n + 1), ∀ j : Fin n, Q j ↔ j.val < k.val := by
  obtain ⟨m, hm⟩ := isLowerSet_iff_exists_eq_setOf_val_lt.1
    (show IsLowerSet {j | Q j} from fun _ _ h ↦ hQ h)
  refine ⟨⟨min m n, by omega⟩, fun j ↦ (Set.ext_iff.1 hm j).trans ?_⟩
  have := j.isLt
  simp only [mem_ofPred_eq]
  omega

/-- Existential quantification over indices of `Fin n` strictly below `t` is equivalent to
existential quantification over natural numbers strictly below `t.val`. -/
theorem exists_lt_iff {n : ℕ} {t : Fin n} {P : ℕ → Prop} :
    (∃ i : Fin n, i < t ∧ P i.val) ↔ ∃ i < t.val, P i :=
  ⟨fun ⟨i, hlt, hp⟩ ↦ ⟨i.val, hlt, hp⟩,
   fun ⟨i, hlt, hp⟩ ↦ ⟨⟨i, lt_trans hlt t.isLt⟩, hlt, hp⟩⟩

/-- Skipping the index `m + 1` of `Fin (m + 3)` and then adding two is skipping the index `1` after
passing to the successor. For `m + 2` consecutive blocks with boundaries `0, …, m + 2`, this says
that merging the last two blocks after a rotation by two blocks is merging the first two blocks and
then rotating by one block. -/
theorem val_succAbove_castSucc_add_two {m : ℕ} (j : Fin (m + 1)) :
    ((last m).succ.castSucc.succAbove j.castSucc : ℕ) + 2 =
      (0 : Fin (m + 1)).succ.castSucc.succAbove j.succ := by
  rw [succAbove_of_castSucc_lt _ _ (by simp [lt_def]),
    succAbove_of_le_castSucc _ _ (by simp [le_def])]
  simp

end Fin

/-- The first value of a strictly increasing finite sequence with at least two indices is less
than its last value. -/
theorem StrictMono.zero_lt_last {α : Type*} [Preorder α] {n : ℕ}
    {x : Fin (n + 1) → α} (hx : StrictMono x)
    (hn : 0 < n) : x 0 < x (Fin.last n) :=
  hx (by simpa only [Fin.lt_def, Fin.val_zero, Fin.val_last] using hn)

/-- Every piece `[x i, x (i + 1)]` lies in `[x 0, x n]`. -/
theorem Monotone.Icc_castSucc_succ_subset {α : Type*} [Preorder α] {n : ℕ}
    {x : Fin (n + 1) → α}
    (hx : Monotone x) (i : Fin n) :
    Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last n)) :=
  Icc_subset_Icc (hx (Fin.zero_le _)) (hx (Fin.le_last _))

/-- In a monotone finite sequence, if `k < i` and `x i ≤ a`, then `x (k + 1) ∈ [x k, a]`. -/
theorem Monotone.succ_mem_Icc_of_lt {α : Type*} [Preorder α] {n : ℕ}
    {x : Fin (n + 1) → α} (hx : Monotone x) {k i : Fin n}
    (hki : k < i) {a : α} (ha : x i.castSucc ≤ a) :
    x k.succ ∈ Icc (x k.castSucc) a :=
  ⟨hx (Fin.castSucc_le_succ k), (hx (Fin.succ_le_castSucc_iff.mpr hki)).trans ha⟩

/-- A monotone finite sequence whose first and last values agree is constant. -/
theorem Monotone.eq_apply_zero_of_zero_eq_last {α : Type*} [PartialOrder α] {n : ℕ}
    {x : Fin (n + 1) → α} (hx : Monotone x) (h : x 0 = x (Fin.last n)) (i : Fin (n + 1)) :
    x i = x 0 :=
  hx.eq_of_ge_of_le h (Fin.zero_le i) (Fin.le_last i)

/-- A block `x i, x (i + 1), …` of finitely many consecutive terms of a monotone sequence is
monotone. -/
theorem Monotone.comp_add_val {α : Type*} [Preorder α] {x : ℕ → α} (hx : Monotone x) (i n : ℕ) :
    Monotone fun j : Fin n ↦ x (i + j) :=
  fun _ _ h ↦ hx (Nat.add_le_add_left (Fin.le_def.1 h) i)
