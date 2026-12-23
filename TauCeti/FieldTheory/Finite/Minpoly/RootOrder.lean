/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Orders of the roots of polynomials over finite fields

Let `k` be a finite field with `q` elements and `x ≠ 0` a root of a nonzero polynomial `c` over
`k` in a field extension of `k`. Then `x ^ (q ^ d - 1) = 1` for some `1 ≤ d ≤ deg c`
(`TauCeti.FiniteField.exists_pow_card_pow_sub_one_eq_one`). The bound `x ^ (q ^ r! - 1) = 1` for
`deg c ≤ r` is `TauCeti.FiniteField.pow_natCard_pow_factorial_sub_one_eq_one`.
-/

public section

open Polynomial

namespace TauCeti.FiniteField

variable {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L] {c : k[X]} {x : L}

/-- A nonzero root `x` of a nonzero polynomial `c` over a finite field `k` with `q` elements has
`x ^ (q ^ d - 1) = 1` for some `1 ≤ d ≤ deg c`. -/
theorem exists_pow_card_pow_sub_one_eq_one (hc : c ≠ 0) (hx : aeval x c = 0) (hx0 : x ≠ 0) :
    ∃ d ∈ Finset.Icc 1 c.natDegree, x ^ (Nat.card k ^ d - 1) = 1 := by
  have hint : IsIntegral k x := (show IsAlgebraic k x from ⟨c, hc, hx⟩).isIntegral
  exact ⟨(minpoly k x).natDegree, Finset.mem_Icc.2 ⟨minpoly.natDegree_pos hint,
    natDegree_le_of_dvd (minpoly.dvd k x hx) hc⟩,
    (minpoly.irreducible hint).pow_card_pow_natDegree_sub_one_eq_one (minpoly.aeval k x)
      (minpoly.coeff_zero_ne_zero hint hx0)⟩

end TauCeti.FiniteField
