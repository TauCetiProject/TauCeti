/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Polynomial coefficient reindexing of skew Laurent operators

The coefficients at exponents at least `b` can be reindexed as the coefficients of an ordinary
polynomial starting at degree zero. This uses only the coefficient data of the operator.
-/

public section

open Multiplicative

namespace SkewMonoidAlgebra

variable {R : Type*} [Semiring R]

/-- The ordinary polynomial whose coefficient at `n` is the coefficient of `P` at `b + n`.
Coefficients at exponents below `b` are discarded. -/
noncomputable def shiftToPolynomialAt (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (b : ℤ) :
    Polynomial R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain
    (fun i : ℕ ↦ ofAdd (b + i)) P.coeff
    (Function.Injective.injOn fun _ _ h ↦ by simpa using h))

/-- The degree `n` coefficient after reindexing is the exponent `b + n` coefficient of `P`. -/
@[simp]
theorem coeff_shiftToPolynomialAt (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (b : ℤ) (n : ℕ) :
    (P.shiftToPolynomialAt b).coeff n = P.coeff (ofAdd (b + n)) := by
  rw [shiftToPolynomialAt, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

end SkewMonoidAlgebra
