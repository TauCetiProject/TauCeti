/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Stars and bars for lists

`List.lengthSumMemEquivFinSum` identifies lists of a fixed length, with letters in a given set and
a condition on the sum, with finite functions having the same values and sum. Its special case
`List.lengthSumEquivFinSum` identifies natural-number lists of a fixed length and sum with
finite functions having that sum. `List.card_length_sum_eq_choose` consequently counts those
lists by stars and bars, using Mathlib's `Sym.equivNatSumOfFintype` and
`Sym.card_sym_eq_choose`.
-/

public section

namespace List

/-- The natural equivalence between words of length `n` with letters in `D` whose sum satisfies `P`
and functions on `Fin n` with values in `D` whose sum satisfies `P`. The forward map is indexed
lookup; the inverse is `List.ofFn`. -/
def lengthSumMemEquivFinSum {M : Type*} [AddCommMonoid M] (D : Set M) (P : M → Prop) (n : ℕ) :
    {w : List M // w.length = n ∧ P w.sum ∧ ∀ d ∈ w, d ∈ D} ≃
      {f : Fin n → M // (∀ i, f i ∈ D) ∧ P (∑ i, f i)} where
  toFun w := ⟨fun i ↦ w.val[i.val]'(w.property.1.symm ▸ i.isLt), by
    obtain ⟨w, rfl, hP, hD⟩ := w
    exact ⟨fun i ↦ hD _ (getElem_mem i.isLt), by rwa [← sum_ofFn, ofFn_getElem]⟩⟩
  invFun f := ⟨ofFn f.val, length_ofFn, by simpa only [sum_ofFn] using f.property.2,
    forall_mem_ofFn_iff.2 f.property.1⟩
  left_inv := by
    rintro ⟨w, rfl, _⟩
    exact Subtype.ext ofFn_getElem
  right_inv f := Subtype.ext <| funext fun i ↦ by simp only [List.getElem_ofFn]

/-- The forward projection is indexed lookup, by definition. -/
@[simp]
theorem lengthSumMemEquivFinSum_apply {M : Type*} [AddCommMonoid M] (D : Set M) (P : M → Prop)
    (n : ℕ) (w : {w : List M // w.length = n ∧ P w.sum ∧ ∀ d ∈ w, d ∈ D}) (i : Fin n) :
    (lengthSumMemEquivFinSum D P n w).val i = w.val[i.val]'(w.property.1.symm ▸ i.isLt) := by
  rfl

/-- The inverse projection is `List.ofFn`, by definition. -/
@[simp]
theorem lengthSumMemEquivFinSum_symm_apply {M : Type*} [AddCommMonoid M] (D : Set M)
    (P : M → Prop) (n : ℕ) (f : {f : Fin n → M // (∀ i, f i ∈ D) ∧ P (∑ i, f i)}) :
    ((lengthSumMemEquivFinSum D P n).symm f).val = ofFn f.val := by
  rfl

/-- Words of length `n` with letters in `D` whose sum satisfies `P` are equinumerous with functions
on `Fin n` with values in `D` whose sum satisfies `P`. -/
theorem card_length_sum_mem_eq_card_fin_sum {M : Type*} [AddCommMonoid M] (D : Set M)
    (P : M → Prop) (n : ℕ) :
    Nat.card {w : List M // w.length = n ∧ P w.sum ∧ ∀ d ∈ w, d ∈ D} =
      Nat.card {f : Fin n → M // (∀ i, f i ∈ D) ∧ P (∑ i, f i)} :=
  Nat.card_congr (lengthSumMemEquivFinSum D P n)

/-- The natural equivalence between natural-number words of length `n` and sum `m` and functions
on `Fin n` with the same sum: the case of `List.lengthSumMemEquivFinSum` without a condition on the
letters. The forward map is indexed lookup; the inverse is `List.ofFn`. -/
def lengthSumEquivFinSum (n m : ℕ) :
    {w : List ℕ // w.length = n ∧ w.sum = m} ≃ {P : Fin n → ℕ // ∑ i, P i = m} :=
  (Equiv.subtypeEquivRight fun _ ↦ by simp).trans <|
    (lengthSumMemEquivFinSum Set.univ (· = m) n).trans <| Equiv.subtypeEquivRight fun _ ↦ by simp

/-- The forward projection is indexed lookup, by `List.lengthSumMemEquivFinSum_apply`. -/
@[simp]
theorem lengthSumEquivFinSum_apply (n m : ℕ)
    (w : {w : List ℕ // w.length = n ∧ w.sum = m}) (i : Fin n) :
    (lengthSumEquivFinSum n m w).val i = w.val[i.val]'(w.property.1.symm ▸ i.isLt) := by
  simp [lengthSumEquivFinSum]

/-- The inverse projection is `List.ofFn`, by `List.lengthSumMemEquivFinSum_symm_apply`. -/
@[simp]
theorem lengthSumEquivFinSum_symm_apply (n m : ℕ)
    (f : {f : Fin n → ℕ // ∑ i, f i = m}) :
    ((lengthSumEquivFinSum n m).symm f).val = List.ofFn f.val := by
  simp [lengthSumEquivFinSum]

/-- Stars and bars counts natural-number words of length `n` and sum `m`. -/
theorem card_length_sum_eq_choose (n m : ℕ) :
    Nat.card {w : List ℕ // w.length = n ∧ w.sum = m} = Nat.choose (n + m - 1) m := by
  calc
    _ = Nat.card {P : Fin n → ℕ // ∑ i, P i = m} :=
      Nat.card_congr (lengthSumEquivFinSum n m)
    _ = Nat.card (Sym (Fin n) m) :=
      Nat.card_congr (Sym.equivNatSumOfFintype (Fin n) m).symm
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

end List
