/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The Jacobi symbol of a finite product

The Jacobi symbol is multiplicative in its numerator (`jacobiSym.mul_left`), so the symbol of a
product over a `Finset` is the product of the symbols (`TauCeti.jacobiSym_prod_left`). This is the
`Finset` form of Mathlib's `jacobiSym.list_prod_left`.
-/

public section

namespace TauCeti

/-- The Jacobi symbol `(∏ i ∈ S, d i / n)` is the product of the symbols `(d i / n)`. -/
theorem jacobiSym_prod_left {ι : Type*} (S : Finset ι) (d : ι → ℤ) (n : ℕ) :
    jacobiSym (∏ i ∈ S, d i) n = ∏ i ∈ S, jacobiSym (d i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, jacobiSym.mul_left, ih]

end TauCeti
