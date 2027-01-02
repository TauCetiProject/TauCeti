/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Products of tuples with one entry appended or changed

This file complements the `OfFn` section of `TauCeti.Algebra.BigOperators.Group.List` with three
facts about the ordered product `(List.ofFn g).prod` of a tuple `g` in a monoid:

* appending an entry `a` multiplies the product on the right by `a` (`List.prod_ofFn_snoc`);
* multiplying one entry on the left by an element `z` commuting with all earlier entries multiplies
  the product on the left by `z` (`List.prod_ofFn_update_mul`);
* the product of a tuple with a single entry `x` different from `1` is `x`
  (`List.prod_ofFn_mulSingle`).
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

/-- The ordered product of a tuple whose only entry different from `1` is `x` is `x`. -/
@[to_additive (attr := simp)
/-- The ordered sum of a tuple whose only entry different from `0` is `x` is `x`. -/]
theorem prod_ofFn_mulSingle {n : ℕ} (i : Fin n) (x : M) :
    (ofFn (Pi.mulSingle i x : Fin n → M)).prod = x := by
  simpa [Pi.mulSingle, Pi.one_def] using
    prod_ofFn_update_mul (z := x) (g := 1) i fun _ _ ↦ Commute.one_left x

end List
