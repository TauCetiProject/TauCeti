/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.Basic

/-!
# Evaluating a fixed polynomial is primitive recursive

Let `R` be a commutative semiring with a primitive-recursive encoding in which addition and
multiplication are primitive recursive, as for `ℕ` and `ℤ`. Then evaluating a fixed multivariate
polynomial `p` over `R` at a point whose coordinates depend primitive recursively on a parameter
is primitive recursive in that parameter (`Primrec.mvPolynomial_eval`). The polynomial is fixed,
not an input: the statement is not uniform in `p`, and needs no encoding of polynomials.

This is how the zero sets of integer polynomials become decidable, and Diophantine sets
recursively enumerable.
-/

public section

open MvPolynomial

namespace Primrec

variable {α R σ : Type*} [Primcodable α] [CommSemiring R] [Primcodable R]

/-- Evaluating a fixed polynomial at a point whose coordinates are primitive recursive in a
parameter is primitive recursive in that parameter, when addition and multiplication of the
coefficients are. -/
theorem mvPolynomial_eval (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R)) (p : MvPolynomial σ R) {f : α → σ → R}
    (hf : ∀ i, Primrec fun a => f a i) : Primrec fun a => eval (f a) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using const r
  | add p q hp hq => simpa using hadd.comp hp hq
  | mul_X p i hp => simpa using hmul.comp hp (hf i)

end Primrec
