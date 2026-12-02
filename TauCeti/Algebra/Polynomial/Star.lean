/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module

/-!
# The involution of a star algebra on polynomial values

Let `R` be a commutative star ring and `A` a star `R`-algebra. The involution of `A` carries the
value of a polynomial `p` at `a` to the value at `star a` of the polynomial with conjugated
coefficients (`Polynomial.star_aeval`). In particular a polynomial with self-adjoint
coefficients takes self-adjoint values at self-adjoint elements, for instance at a hermitian
matrix.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- The involution carries the value of `p` at `a` to the value at `star a` of `p` with its
coefficients conjugated. -/
theorem star_aeval (p : R[X]) (a : A) :
    star (aeval a p) = aeval (star a) (p.map (starRingEnd R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r =>
    simp [← algebraMap_star_comm, Algebra.commutes, starRingEnd_apply]

end Polynomial
