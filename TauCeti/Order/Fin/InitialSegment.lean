/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Order.Extension.Fintype
import TauCeti.Order.Fin.Basic

/-!
# Initial segments of `Fin n`

The sets of a chain of subsets of a finite type with `n` elements become initial segments of
`Fin n` under a common enumeration of the type: list the elements contained in more sets of the
chain first.

The indicator functions of two initial segments of `Fin (n + 1)` can agree up to a constant away
from one index without being equal, and we determine when.

## Main results

* `IsChain.exists_equiv_fin_forall_mem_iff_lt`: the enumeration.
* `Fin.forall_ne_ite_lt_sub_eq_ite_lt_iff`: the initial segments whose indicators differ by a
  constant away from one index.
-/

public section

/-- A chain of subsets of a type with `n` elements consists of initial segments for a suitable
enumeration of the type by `Fin n`. -/
theorem IsChain.exists_equiv_fin_forall_mem_iff_lt {α : Type*} [Finite α] {n : ℕ}
    {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) (hn : Nat.card α = n) :
    ∃ e : α ≃ Fin n, ∀ S ∈ C, ∃ t : Fin (n + 1), ∀ a, a ∈ S ↔ (e a).castSucc < t := by
  have := Fintype.ofFinite α
  -- List the elements contained in more sets of the chain first.
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_lt_of_lt (fun a : α ↦ {S ∈ C | a ∈ S})
    (Nat.card_eq_fintype_card.symm.trans hn)
  refine ⟨e.symm, fun S hS ↦ ?_⟩
  obtain ⟨t, ht⟩ := Fin.exists_forall_iff_val_lt (Q := fun k ↦ e k ∈ S) fun k l hkl hl ↦ by
    by_contra hk
    -- Every set of the chain containing `e k` contains `S`, hence `e l`. The set `S`
    -- itself contains only `e l`.
    refine hkl.not_gt (he k l (Set.ssubset_iff_exists.2
      ⟨fun T hT ↦ ⟨hT.1, ?_⟩, S, ⟨hS, hl⟩, fun h ↦ hk h.2⟩))
    exact (hC.total hS hT.1).elim (fun hST ↦ hST hl) fun hTS ↦ absurd (hTS hT.2) hk
  exact ⟨t, fun a ↦ by simpa [Fin.lt_def] using ht (e.symm a)⟩

/-- **Initial segments whose indicators differ by a constant away from one index.** For `n ≠ 0`, the
indicators of `{i | i < j}` and `{i | i < k}` in `Fin (n + 1)` differ by the constant `x` at all
indices other than `a` exactly when `j = k` and `x = 0`, or `j` and `k` are `a` and its cyclic
successor `a + 1` in some order. In the second case `x` is `0` unless `a` is the last index, and
then it is `1` or `-1`. -/
theorem Fin.forall_ne_ite_lt_sub_eq_ite_lt_iff {n : ℕ} (hn : n ≠ 0) {a j k : Fin (n + 1)}
    {x : ℤ} :
    (∀ i ≠ a, (if i < j then 1 else 0) - x = if i < k then 1 else 0) ↔
      k = j ∧ x = 0 ∨
      j = a ∧ k = a + 1 ∧ x = (if a = Fin.last n then 1 else 0) ∨
      j = a + 1 ∧ k = a ∧ x = if a = Fin.last n then -1 else 0 := by
  have hb : ((a + 1 : Fin (n + 1)) : ℕ) = if a = Fin.last n then 0 else (a : ℕ) + 1 :=
    Fin.val_add_one a
  generalize a + 1 = b at *
  constructor
  · intro h
    have key (i : ℕ) (hin : i ≤ n) (hi : i ≠ a) :
        (i < j ∧ i < k ∧ x = 0) ∨ (i < j ∧ k ≤ i ∧ x = 1) ∨ (j ≤ i ∧ i < k ∧ x = -1) ∨
          (j ≤ i ∧ k ≤ i ∧ x = 0) := by
      have := h ⟨i, Nat.lt_succ_of_le hin⟩ (Fin.ne_of_val_ne hi)
      simp only [Fin.lt_def] at this
      split_ifs at this <;> omega
    clear h
    -- It suffices to test the indices `0`, `j`, `k`, `n` and the successor of `min j k`.
    have h₀ := key 0
    have h₁ := key j
    have h₂ := key k
    have h₃ := key n
    have h₄ := key (min (j : ℕ) k + 1)
    clear key
    simp only [Fin.ext_iff, Fin.val_last] at *
    split_ifs at * <;> omega
  · rintro h i hi
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_last, ne_eq] at *
    split_ifs at * <;> omega
