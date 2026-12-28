/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.List.Cycle

/-!
# Powers and cyclic words in the free monoid

The `n`-th power of a word `u` in `FreeMonoid α` is the concatenation of `n` copies of `u`
(`FreeMonoid.toList_pow`). The products `u * v` and `v * u` have the same cyclic word
(`FreeMonoid.coe_toList_mul_comm`).
-/

public section

namespace FreeMonoid

variable {α : Type*}

/-- The underlying list of a power `u ^ n` in the free monoid is `n` copies of `u` concatenated. -/
@[to_additive (attr := simp) /-- The underlying list of a multiple `n • u` in the free additive
monoid is `n` copies of `u` concatenated. -/]
theorem toList_pow (u : FreeMonoid α) (n : ℕ) :
    (u ^ n).toList = (List.replicate n u.toList).flatten := by
  rw [← List.prod_replicate, toList_prod, List.map_replicate]

/-- The cyclic word of a product does not depend on the order of the factors. -/
@[to_additive /-- The cyclic word of a sum does not depend on the order of the summands. -/]
theorem coe_toList_mul_comm (u v : FreeMonoid α) :
    ((u * v).toList : Cycle α) = ((v * u).toList : Cycle α) := by
  rw [toList_mul, toList_mul]
  exact Cycle.coe_eq_coe.2 List.isRotated_append

end FreeMonoid
