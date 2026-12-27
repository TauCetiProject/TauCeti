/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import TauCeti.Data.List.OfFn

/-!
# Products of tuples with one entry appended, removed or changed

This file complements the `OfFn` section of `TauCeti.Algebra.BigOperators.Group.List` with three
facts about the ordered product `(List.ofFn g).prod` of a tuple `g` in a monoid:

* appending an entry `a` multiplies the product on the right by `a` (`List.prod_ofFn_snoc`);
* removing an entry has the same effect on the product as replacing it by `1`
  (`List.prod_ofFn_removeNth`);
* multiplying one entry on the left by an element `z` commuting with all earlier entries multiplies
  the product on the left by `z` (`List.prod_ofFn_update_mul`).
-/

public section

namespace List

variable {M : Type*} [Monoid M]

/-- **Appending an entry** `a` to a tuple multiplies its ordered product on the right by `a`. -/
@[to_additive /-- **Appending an entry** `a` to a tuple adds `a` on the right to its ordered
sum. -/]
theorem prod_ofFn_snoc {n : ℕ} (g : Fin n → M) (a : M) :
    (ofFn (Fin.snoc (α := fun _ ↦ M) g a)).prod = (ofFn g).prod * a := by
  rw [ofFn_succ', prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Removing an entry** of a tuple has the same effect on its ordered product as replacing the
entry by `1`. -/
@[to_additive /-- **Removing an entry** of a tuple has the same effect on its ordered sum as
replacing the entry by `0`. -/]
theorem prod_ofFn_removeNth {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 1) → M) :
    (ofFn (i.removeNth g)).prod = (ofFn (Function.update g i 1)).prod := by
  have hi : (i : ℕ) < (ofFn (Function.update g i 1)).length := by
    rw [length_ofFn]
    exact i.isLt
  have hi1 : (ofFn (Function.update g i 1))[(i : ℕ)] = 1 := by
    rw [List.getElem_ofFn, Fin.eta, Function.update_self]
  have h := mul_prod_eraseIdx hi fun a _ ↦ by
    rw [hi1]
    exact Commute.one_left a
  rw [hi1, one_mul, eraseIdx_ofFn] at h
  rw [← h]
  congr 2 with k
  rw [Function.update_of_ne (Fin.succAbove_ne i k), Fin.removeNth_apply]

/-- **Multiplying one entry by a commuting element.** If `z` commutes with the entries of `g`
before `gᵢ`, replacing `gᵢ` by `z gᵢ` multiplies the ordered product of `g` on the left by `z`. -/
@[to_additive /-- **Adding a commuting element to one entry.** If `z` commutes with the entries of
`g` before `gᵢ`, replacing `gᵢ` by `z + gᵢ` adds `z` on the left to the ordered sum of `g`. -/]
theorem prod_ofFn_update_mul {n : ℕ} {z : M} {g : Fin n → M} (i : Fin n)
    (hg : ∀ j < i, Commute (g j) z) :
    (ofFn (Function.update g i (z * g i))).prod = z * (ofFn g).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [ofFn_succ, ofFn_succ (f := g), prod_cons, prod_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne, mul_assoc]
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, ← mul_assoc, ← (hg 0 j.succ_pos).eq,
        mul_assoc, ← ih j fun k hk ↦ hg k.succ (Fin.succ_lt_succ_iff.2 hk)]
      congr 3
      exact Function.update_comp_eq_of_injective g (Fin.succ_injective _) j _

end List
