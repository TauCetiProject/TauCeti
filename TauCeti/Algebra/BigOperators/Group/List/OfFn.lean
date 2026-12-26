/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Products of tuples with one entry changed

This file complements the `OfFn` section of `TauCeti.Algebra.BigOperators.Group.List` with two
facts about the ordered product `(List.ofFn g).prod` of a tuple `g` in a monoid:

* appending the entry `1` does not change the product (`List.prod_ofFn_snoc_one`);
* multiplying one entry on the left by an element `z` commuting with every entry multiplies the
  product on the left by `z` (`List.prod_ofFn_update_mul`).
-/

public section

namespace List

variable {M : Type*} [Monoid M]

/-- **Appending the entry `1`** to a tuple does not change its ordered product. -/
@[to_additive /-- **Appending the entry `0`** to a tuple does not change its
sum. -/]
theorem prod_ofFn_snoc_one {n : ℕ} (g : Fin n → M) :
    (ofFn (Fin.snoc (α := fun _ ↦ M) g 1)).prod = (ofFn g).prod := by
  rw [ofFn_succ', prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]

/-- **Multiplying one entry by a commuting element.** If `z` commutes with every entry of `g`,
replacing `gᵢ` by `z gᵢ` multiplies the ordered product of `g` on the left by `z`. -/
@[to_additive /-- **Adding a commuting element to one entry.** If `z` commutes with every entry
of `g`, replacing `gᵢ` by `z + gᵢ` adds `z` on the left to the sum of `g`. -/]
theorem prod_ofFn_update_mul {n : ℕ} {z : M} {g : Fin n → M} (hg : ∀ j, Commute (g j) z)
    (i : Fin n) : (ofFn (Function.update g i (z * g i))).prod = z * (ofFn g).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [ofFn_succ, ofFn_succ (f := g), prod_cons, prod_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne, mul_assoc]
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, ← mul_assoc, ← (hg 0).eq, mul_assoc,
        ← ih (fun k ↦ hg k.succ) j]
      congr 3
      exact Function.update_comp_eq_of_injective g (Fin.succ_injective _) j _

end List
