/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
import TauCeti.NumberTheory.MahlerMeasure

/-!
# Finiteness of Weil polynomials

For every `q` and `n` there are only finitely many Weil `q`-polynomials of degree `n`
(`TauCeti.finite_setOf_isWeilPolynomial_natDegree_eq`). All their complex roots have absolute
value `√q`, so this is a case of `Polynomial.finite_monic_norm_aroots_eq`. With the coefficient
bounds `TauCeti.IsWeilPolynomial.abs_coeff_le`, the Weil `q`-polynomials of a given degree form a
finite list with explicit bounds on the coefficients.

## Main statements

* `TauCeti.finite_setOf_isWeilPolynomial_natDegree_eq`: for every `q` and `n`, there are only
  finitely many Weil `q`-polynomials of degree `n`.
-/

public section

namespace TauCeti

open Polynomial

/-- **Finiteness of Weil polynomials.** For every `q` and `n`, there are only finitely many Weil
`q`-polynomials of degree `n`: all their complex roots have absolute value `√q`
(`Polynomial.finite_monic_norm_aroots_eq`). -/
theorem finite_setOf_isWeilPolynomial_natDegree_eq (q n : ℕ) :
    {P : ℤ[X] | IsWeilPolynomial q P ∧ P.natDegree = n}.Finite :=
  (Polynomial.finite_monic_norm_aroots_eq n (Real.sqrt q)).subset fun _ ⟨hP, hn⟩ ↦
    ⟨hP.monic, hn.le, fun _ hz ↦ hP.norm_eq_of_mem_aroots hz⟩

end TauCeti
