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

`List.lengthSumEquivFinSum` identifies natural-number lists of a fixed length and sum with
finite functions having that sum. `List.card_length_sum_eq_choose` consequently counts those
lists by stars and bars, using Mathlib's `Sym.equivNatSumOfFintype` and
`Sym.card_sym_eq_choose`.
-/

public section

namespace List

/-- The natural equivalence between natural-number words of length `n` and sum `m` and functions
on `Fin n` with the same sum. The forward map is indexed lookup; the inverse is `List.ofFn`. -/
noncomputable def lengthSumEquivFinSum (n m : ℕ) :
    {w : List ℕ // w.length = n ∧ w.sum = m} ≃ {P : Fin n → ℕ // ∑ i, P i = m} :=
  (((Equiv.vectorEquivFin ℕ n).symm.subtypeEquiv
    (p := fun x => (∑ i, x i) = m)
    (q := fun x : List.Vector ℕ n => x.val.sum = m) (fun x => by
      -- Identify the vector recovered from `x` with `ofFn x`; its underlying list is then
      -- `List.ofFn x`, so the pinned conversion and sum formulas apply without further unfolding.
      have hvec : (Equiv.vectorEquivFin ℕ n).symm x = List.Vector.ofFn x := rfl
      have hlist : (List.Vector.ofFn x).val = List.ofFn x := List.Vector.toList_ofFn x
      rw [hvec, hlist, List.sum_ofFn])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : List ℕ => x.length = n)
      (fun x => x.sum = m))).symm

@[simp]
theorem lengthSumEquivFinSum_apply (n m : ℕ)
    (w : {w : List ℕ // w.length = n ∧ w.sum = m}) (i : Fin n) :
    (lengthSumEquivFinSum n m w).val i = w.val.get (Fin.cast w.property.1.symm i) := by
  rfl

@[simp]
theorem lengthSumEquivFinSum_symm_apply (n m : ℕ)
    (f : {f : Fin n → ℕ // ∑ i, f i = m}) :
    ((lengthSumEquivFinSum n m).symm f).val = List.ofFn f.val := by
  have hofFn : (List.ofFn f.val).length = n ∧ (List.ofFn f.val).sum = m := by
    refine ⟨List.length_ofFn, ?_⟩
    simpa only [List.sum_ofFn] using f.property
  have hsymm : (lengthSumEquivFinSum n m).symm f = ⟨List.ofFn f.val, hofFn⟩ := by
    apply (lengthSumEquivFinSum n m).injective
    apply Subtype.ext
    funext i
    rw [Equiv.apply_symm_apply]
    simp
  exact congrArg Subtype.val hsymm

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
