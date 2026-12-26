/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.Sub.Basic

/-!
# Fibers of positive-natural multiplication and addition

The fiber of `(m, j) ↦ h * m + j` over `t` is parametrized by the first coordinates
from zero through `t / h`, for positive `h`.
-/

public section

namespace PNat

/-- The pairs with `h * m + j = t` are equivalent to the possible first coordinates. -/
def mulAddFiberEquiv (h : ℕ+) (t : ℕ) :
    {p : ℕ × ℕ // (h : ℕ) * p.1 + p.2 = t} ≃ Fin (t / (h : ℕ) + 1) where
  toFun p := ⟨p.val.1, Nat.lt_succ_of_le <| (Nat.le_div_iff_mul_le h.pos).2 <| by
    rw [Nat.mul_comm]
    exact (Nat.le_add_right _ _).trans_eq p.property⟩
  invFun m := ⟨(m, t - (h : ℕ) * m), by
    have hm := (Nat.le_div_iff_mul_le h.pos).1 (Nat.le_of_lt_succ m.isLt)
    exact Nat.add_sub_of_le (by simpa only [Nat.mul_comm] using hm)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (tsub_eq_of_eq_add_rev p.property.symm))
  right_inv m := Fin.ext rfl

/-- The equivalence projects to the first coordinate. -/
@[simp] theorem mulAddFiberEquiv_apply (h : ℕ+) (t : ℕ)
    (p : {p : ℕ × ℕ // (h : ℕ) * p.1 + p.2 = t}) :
    (mulAddFiberEquiv h t p : ℕ) = p.val.1 := (rfl)

/-- The inverse recovers the second coordinate by subtraction. -/
@[simp] theorem mulAddFiberEquiv_symm_apply (h : ℕ+) (t : ℕ) (m : Fin (t / (h : ℕ) + 1)) :
    ((mulAddFiberEquiv h t).symm m).val = (m.val, t - (h : ℕ) * m) := (rfl)

end PNat
