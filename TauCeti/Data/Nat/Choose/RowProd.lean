/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Data.Nat.Cast.Prod
import TauCeti.Data.Nat.Choose.IsUnit

/-!
# The product of a row of Pascal's triangle

`Nat.chooseRowProd n` is the product of the binomial coefficients `n.choose i` for `0 ≤ i ≤ n`. It
collects into one number the condition that all of them cast to units in a semiring.

## Main definitions

* `Nat.chooseRowProd`: the product `∏ i ≤ n, n.choose i`.

## Main results

* `Nat.isUnit_natCast_chooseRowProd_iff`: the row product casts to a unit in a semiring `R` if and
  only if every entry in the row casts to a unit in `R`.
* `IsUnit.natCast_chooseRowProd_of_natCast_factorial`: if `m !` casts to a unit in `R` and
  `n ≤ m`, then `Nat.chooseRowProd n` casts to a unit in `R`.
* `Nat.isUnit_natCast_chooseRowProd_iff_of_charP`: if `R` has prime characteristic `p`, then
  `Nat.chooseRowProd n` casts to a unit in `R` exactly when `n + 1 = (a + 1) pᵐ` with `a < p`.
-/

public section

open Finset

namespace Nat

/-- The product `∏ i ≤ n, n.choose i` of a row of Pascal's triangle. -/
def chooseRowProd (n : ℕ) : ℕ :=
  ∏ i ∈ range (n + 1), n.choose i

/-- `Nat.chooseRowProd n` is the product of the `n.choose i` for `i ≤ n`. -/
theorem chooseRowProd_def (n : ℕ) : chooseRowProd n = ∏ i ∈ range (n + 1), n.choose i := by
  rfl

/-- The product of row zero is one. -/
@[simp]
theorem chooseRowProd_zero : chooseRowProd 0 = 1 := by
  simp [chooseRowProd_def]

/-- The product of row one is one. -/
@[simp]
theorem chooseRowProd_one : chooseRowProd 1 = 1 := by
  simp [chooseRowProd_def, prod_range_succ]

/-- The product of every row of Pascal's triangle is positive. -/
theorem chooseRowProd_pos (n : ℕ) : 0 < chooseRowProd n := by
  rw [chooseRowProd_def]
  exact Nat.pos_of_ne_zero <| prod_ne_zero_iff.mpr fun _ hi ↦
    choose_ne_zero (mem_range_succ_iff.mp hi)

section Semiring

variable {R : Type*} [Semiring R] {n : ℕ}

/-- The row product casts to a unit in a semiring `R` if and only if all entries in the row
cast to units in `R`. -/
theorem isUnit_natCast_chooseRowProd_iff :
    IsUnit (chooseRowProd n : R) ↔ ∀ i ≤ n, IsUnit (n.choose i : R) := by
  simp only [chooseRowProd_def, IsUnit.natCast_prod_iff, mem_range_succ_iff]

/-- If `m !` casts to a unit in a semiring `R` and `n ≤ m`, then the product of row `n` casts to
a unit in `R`. -/
theorem _root_.IsUnit.natCast_chooseRowProd_of_natCast_factorial {m : ℕ} (hm : IsUnit (m ! : R))
    (hn : n ≤ m) : IsUnit (chooseRowProd n : R) :=
  isUnit_natCast_chooseRowProd_iff.mpr fun _ hi ↦ hm.natCast_choose_of_natCast_factorial hn hi

/-- In a semiring `R` of prime characteristic `p`, the product of row `n` casts to a unit in `R`
if and only if `n + 1 = (a + 1) pᵐ` for some `a < p`. -/
theorem isUnit_natCast_chooseRowProd_iff_of_charP (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsUnit (chooseRowProd n : R) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m := by
  rw [isUnit_natCast_chooseRowProd_iff, forall_isUnit_natCast_choose_iff_of_charP]

end Semiring

end Nat
