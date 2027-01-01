/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Polynomials in elements of degree one of a graded algebra

Let `⨁ i, A i` be a commutative `ℕ`-graded algebra and `(aᵢ)` a family of elements of degree
one. Evaluating polynomials at the `aᵢ` respects the gradings: the component of degree `d` of the
value `p(a)` is the value of the homogeneous component of degree `d` of `p`
(`DirectSum.aeval_of_one_homogeneousComponent`). This is the special case of
`MvPolynomial.aeval_weightedHomogeneousComponent` for the summand grading `DirectSum.summand` and
all weights equal to one, and the version in several variables of `DirectSum.aeval_of_one_apply`.
-/

public section

namespace DirectSum

open MvPolynomial

variable {σ R : Type*} [CommSemiring R] {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] [GCommSemiring A] [GAlgebra R A]

/-- **The components of a polynomial in elements of degree one**: the value at `a` of the
homogeneous component of degree `d` of a polynomial `p` is the component of degree `d` of the value
`p(a)`. -/
theorem aeval_of_one_homogeneousComponent (a : σ → A 1) (p : MvPolynomial σ R) (d : ℕ) :
    aeval (fun i ↦ of A 1 (a i)) (homogeneousComponent d p) =
      of A d (aeval (fun i ↦ of A 1 (a i)) p d) :=
  (aeval_weightedHomogeneousComponent (summand R A) (w := 1) (fun i ↦ of_mem_summand 1 (a i))
    p d).trans (coe_decompose_summand _ d)

end DirectSum
