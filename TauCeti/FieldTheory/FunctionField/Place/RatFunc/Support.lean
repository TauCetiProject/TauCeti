/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# A rational function has nonzero order at finitely many finite places

The finite places of the rational function field `k(x)` are indexed by the monic irreducible
polynomials `q ∈ k[X]` (`TauCeti.Place.ratFuncEquivMonicIrreducible`). This file records that a
rational function has nonzero order at only finitely many of them, the form of Stichtenoth's
Corollary 1.3.4 (`TauCeti.Place.finite_setOf_ord_ne_zero`) indexed by polynomials. It is the
finiteness that makes the family of residues at the finite places of `k(x)` land in a direct sum
indexed by the monic irreducible polynomials.

## Main results

* `TauCeti.Place.finite_setOf_ord_adicOfIrreducible_ne_zero`: for `f ∈ k(x)`, the monic
  irreducible polynomials `q` with `ord_{P_q} f ≠ 0` form a finite set.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.2.2 and Corollary 1.3.4.
-/

public section

open Polynomial

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- **A rational function has nonzero order at only finitely many finite places**, indexed by
monic irreducible polynomials: for `f ∈ k(x)`, the monic irreducible `q ∈ k[X]` with
`ord_{P_q} f ≠ 0` are finitely many. -/
theorem finite_setOf_ord_adicOfIrreducible_ne_zero (f : RatFunc k) :
    {q : {q : k[X] // q.Monic ∧ Irreducible q} |
      (adicOfIrreducible q.property.2).ord f ≠ 0}.Finite :=
  ((finite_setOf_ord_ne_zero (IsFunctionField.ratFunc k) f).preimage
    ((ratFuncEquivMonicIrreducible k).injective.comp (Option.some_injective _)).injOn).subset
      fun q hq ↦ by simpa using hq

end TauCeti.Place
