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
  have ofFn_transport (w : List ℕ) {n : ℕ} (h : w.length = n) :
      (List.ofFn fun i : Fin n => w[i.val]'(h.symm ▸ i.isLt)) = w := by
    subst n
    exact List.ofFn_getElem
  { toFun w :=
      ⟨fun i : Fin n => w.val[i.val]'(w.property.1.symm ▸ i.isLt), by
        calc
          ∑ i : Fin n, w.val[i.val]'(w.property.1.symm ▸ i.isLt) =
              (List.ofFn fun i : Fin n => w.val[i.val]'(w.property.1.symm ▸ i.isLt)).sum :=
            List.sum_ofFn.symm
          _ = w.val.sum := by rw [ofFn_transport w.val w.property.1]
          _ = m := w.property.2⟩
    invFun f :=
      ⟨List.ofFn f.val, List.length_ofFn, by simpa only [List.sum_ofFn] using f.property⟩
    left_inv w := by
      apply Subtype.ext
      exact ofFn_transport w.val w.property.1
    right_inv f := by
      apply Subtype.ext
      funext i
      simp only [List.getElem_ofFn] }

/-- The forward projection is indexed lookup, by definition. -/
@[simp]
theorem lengthSumEquivFinSum_apply (n m : ℕ)
    (w : {w : List ℕ // w.length = n ∧ w.sum = m}) (i : Fin n) :
    (lengthSumEquivFinSum n m w).val i = w.val[i.val]'(w.property.1.symm ▸ i.isLt) := by
  rfl

/-- The inverse projection is `List.ofFn`, by definition. -/
@[simp]
theorem lengthSumEquivFinSum_symm_apply (n m : ℕ)
    (f : {f : Fin n → ℕ // ∑ i, f i = m}) :
    ((lengthSumEquivFinSum n m).symm f).val = List.ofFn f.val := by
  rfl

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
