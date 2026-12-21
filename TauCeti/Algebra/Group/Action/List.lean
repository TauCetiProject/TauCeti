/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Notation.Defs
import Mathlib.Data.Nat.Find

/-!
# Actions of list products

Evaluation of a list product and its inverse in a monoid or group action as a right fold and a
left fold of inverse actions (`List.prod_smul`, `List.inv_prod_smul`).

For a family `x : ι → M` in a monoid acting on a type with a zero, if all words of some length in
the `x i` send `v ≠ 0` to zero, then some word sends `v` to a nonzero element that every `x i`
sends to zero (`TauCeti.exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero`). Raising operators
of representations use this to produce highest-weight vectors.
-/

public section

namespace List

/-- Evaluating a list product in a monoid action applies the factors from right to left. -/
theorem prod_smul {M α : Type*} [Monoid M] [MulAction M α] (l : List M) (a : α) :
    l.prod • a = l.foldr (· • ·) a := by
  induction l with
  | nil => simp
  | cons m l ih => simp [mul_smul, ih]

/-- Evaluating the inverse of a list product in a group action applies the inverse factors from
left to right. -/
theorem inv_prod_smul {G α : Type*} [Group G] [MulAction G α] (l : List G) (a : α) :
    (l.prod)⁻¹ • a = l.foldl (fun x g => g⁻¹ • x) a := by
  induction l generalizing a with
  | nil => simp
  | cons g l ih => simp [mul_inv_rev, mul_smul, ih]

end List

/-- If all words of some length in the family `x` send `v ≠ 0` to zero, then some word sends `v` to
a nonzero element that every `x i` sends to zero. The action need not fix zero. -/
theorem TauCeti.exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero {ι M V : Type*} [Monoid M]
    [Zero V] [MulAction M V] (x : ι → M) {v : V} (hv : v ≠ 0)
    (h : ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map x).prod • v = 0) :
    ∃ w : List ι, (w.map x).prod • v ≠ 0 ∧ ∀ i, x i • (w.map x).prod • v = 0 := by
  classical
  have hl := Nat.find_spec h
  have hpos : Nat.find h ≠ 0 := fun h0 => hv (by simpa using hl [] h0.symm)
  have hlt := Nat.find_min h (Nat.sub_one_lt hpos)
  push Not at hlt
  obtain ⟨w, hw, hne⟩ := hlt
  refine ⟨w, hne, fun i => ?_⟩
  simpa [mul_smul] using hl (i :: w) (by rw [List.length_cons, hw]; omega)
