/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Polynomial evaluation in a star algebra

Let `A` be a star algebra over a commutative semiring `R`. This file relates `Polynomial.aeval`
to the star operation and to conjugation by unitaries.

## Main results

* `Polynomial.commute_star_aeval_aeval`: if `x` is normal, `star (aeval x z)` commutes with
  `aeval x w`.
* `Polynomial.aeval_eq_mul_mul_star_of_mul_eq_mul`: if `x * c = c * y` for a unitary `c`, then
  `aeval x z = c * aeval y z * star c`.
* `IsSelfAdjoint.aeval`: a polynomial with coefficients fixed by the star, evaluated at a
  self-adjoint element, is self-adjoint.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]

/-- At a normal element `x`, the adjoint of `aeval x z` commutes with `aeval x w`. -/
theorem commute_star_aeval_aeval (x : A) [IsStarNormal x] (z w : R[X]) :
    Commute (star (aeval x z)) (aeval x w) := by
  have h : Commute (star x) (aeval x z) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R x) (star_comm_self' x)
  have h' : Commute (star (aeval x z)) x := by simpa using h.star_star.symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R x) h'

/-- If `x * c = c * y` for a unitary `c`, then `aeval x z = c * aeval y z * star c`. -/
theorem aeval_eq_mul_mul_star_of_mul_eq_mul {x y : A} {c : unitary A} (hc : x * c = c * y)
    (z : R[X]) : aeval x z = c * aeval y z * star (c : A) := by
  have hx : x = Unitary.conjStarAlgAut R A c y := by
    simp [← hc, mul_assoc]
  rw [hx, aeval_algHom_apply (Unitary.conjStarAlgAut R A c), Unitary.conjStarAlgAut_apply]

end Polynomial

namespace IsSelfAdjoint

variable {R A : Type*} [CommSemiring R] [StarRing R] [TrivialStar R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A polynomial with coefficients fixed by the star, such as a real polynomial, evaluated at a
self-adjoint element is self-adjoint. -/
protected theorem aeval {x : A} (hx : IsSelfAdjoint x) (p : Polynomial R) :
    IsSelfAdjoint (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact (IsSelfAdjoint.all c).smul (hx.pow n)

end IsSelfAdjoint
