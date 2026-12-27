/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Coordinate.Quotient
public import TauCeti.RingTheory.Node.ExtendedRees
public import TauCeti.RingTheory.Node.PolynomialBase

/-!
# Example: the Rees ring of the `(q ^ m - 1)`-adic filtration

Let `A` be a commutative ring and `m ≥ 1`. The `(q ^ m - 1)`-adic filtration of `A[q]` is encoded by
the graded ring `A[q, β, t] ⧸ (β t - (q ^ m - 1))` with `q, β, t` in degrees `0, 1, -1`. Here `t` is
the parameter of the extended Rees algebra and `β` is the element `q ^ m - 1`, placed in filtration
degree one. In the library this is `TauCeti.NodeAlgebra A[X] (X ^ m - 1)`, with `t` and `β` the
coordinates `0` and `1`, and `q` the image of `X`.

* The element `q ^ m - 1` is a nonzerodivisor for `m ≥ 1`, even if `A` has zero divisors
  (`TauCeti.XPowSubOneExample.mem_nonZeroDivisors`). So the ring above is the extended Rees algebra,
  and its quotient by `t` is the associated graded ring. For `m = 0` the comparison map is not
  injective.
* The quotient by `β` is `(A[q] ⧸ (q ^ m - 1))[t]`, the Rees ring of the trivial filtration.
* For `m = 1` the ring is the polynomial ring `A[t, β]`, and `q = 1 + t β`. So `q` becomes `1`, and
  not `0`, modulo `β`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §3.1, proof of
  Lemma 3.9, and §3.2, Theorem 3.11.
-/

public section

open Polynomial TauCeti.NodeAlgebra

namespace TauCeti.XPowSubOneExample

variable (A : Type*) [CommRing A]

/-- For `m ≥ 1`, the polynomial `q ^ m - 1` is a nonzerodivisor over every commutative ring. -/
theorem mem_nonZeroDivisors {m : ℕ} (hm : m ≠ 0) : (X ^ m - 1 : A[X]) ∈ nonZeroDivisors A[X] :=
  (monic_X_pow_sub_C (1 : A) hm).mem_nonZeroDivisors

/-! ### The presentation -/

/-- The relation is `β t - (q ^ m - 1)`, in the variables `q, β, t`. -/
theorem polynomialRelation_eq (m : ℕ) :
    polynomialRelation (X ^ m - 1 : A[X]) = .X 1 * .X 2 - (.X 0 ^ m - 1) := by
  simp [polynomialRelation_def]

/-- A triple `(q, β, t)` satisfies the relation exactly when `β t = q ^ m - 1`, for every `m`. -/
example (m : ℕ) (q β t : A) :
    MvPolynomial.eval ![q, β, t] (.X 1 * .X 2 - (.X 0 ^ m - 1)) = 0 ↔ β * t = q ^ m - 1 := by
  simp [sub_eq_zero]

example : MvPolynomial.eval ![2, 3, 1] (polynomialRelation (X ^ 2 - 1 : ℤ[X])) = 0 := by
  simp [polynomialRelation_eq]

example : MvPolynomial.eval ![2, 2, 1] (polynomialRelation (X ^ 2 - 1 : ℤ[X])) = -1 := by
  simp [polynomialRelation_eq]

example : MvPolynomial.eval ![2, 1, 1] (polynomialRelation (X ^ 1 - 1 : ℤ[X])) = 0 := by
  rw [polynomialRelation_eq]
  simp

example : MvPolynomial.eval ![2, 0, 0] (polynomialRelation (X ^ 0 - 1 : ℤ[X])) = 0 := by
  rw [polynomialRelation_eq]
  simp

/-! ### Comparison with the filtration -/

/-- For `m ≥ 1` the ring is the extended Rees algebra of `(q ^ m - 1)`. -/
noncomputable example {m : ℕ} (hm : m ≠ 0) :
    NodeAlgebra A[X] (X ^ m - 1) ≃ₐ[A[X]] (Ideal.span {(X ^ m - 1 : A[X])}).extendedReesAlgebra :=
  extendedReesEquiv (mem_nonZeroDivisors A hm)

/-- For `m ≥ 1` the quotient by `t` is the associated graded ring. -/
noncomputable example {m : ℕ} (hm : m ≠ 0) :
    (NodeAlgebra A[X] (X ^ m - 1) ⧸ Ideal.span {coord (X ^ m - 1 : A[X]) 0}) ≃ₐ[A[X]]
      (Ideal.span {(X ^ m - 1 : A[X])}).AssociatedGraded :=
  quotientCoordZeroEquivAssociatedGraded (mem_nonZeroDivisors A hm)

/-- The quotient by `β` is the polynomial ring `(A[q] ⧸ (q ^ m - 1))[t]`, for every `m`. -/
noncomputable example (m : ℕ) :
    (NodeAlgebra A[X] (X ^ m - 1) ⧸ Ideal.span {coord (X ^ m - 1 : A[X]) 1}) ≃ₐ[A[X]]
      (A[X] ⧸ Ideal.span {(X ^ m - 1 : A[X])})[X] :=
  quotientCoordEquiv _ 1

/-- Under this isomorphism `t` becomes the variable. -/
example (m : ℕ) :
    quotientCoordEquiv (X ^ m - 1 : A[X]) 1 (Ideal.Quotient.mk _ (coord _ 0)) = X := by
  simp

/-- For `m = 0` the comparison map is not injective: the filtration vanishes in positive degrees,
but `β` is not zero. -/
example [Nontrivial A] : ¬ Function.Injective (toExtendedRees (X ^ 0 - 1 : A[X])) := by
  rw [toExtendedRees_injective_iff, pow_zero, sub_self]
  exact zero_notMem_nonZeroDivisors

/-! ### The polynomial ring for `m = 1` -/

/-- For `m = 1` the generator `q` is `1 + t β` in the polynomial ring `A[t, β]`. -/
example :
    mvPolynomialEquivOfEqXSubC (c := (1 : A)) (by simp)
      (algebraMap A[X] (NodeAlgebra A[X] (X ^ 1 - 1)) X) = 1 + .X 0 * .X 1 := by
  simp

/-- Modulo `β`, the generator `q` becomes `1`. -/
example :
    Ideal.Quotient.mk (Ideal.span {coord (X ^ 1 - 1 : A[X]) 1}) (algebraMap A[X] _ X) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  exact ⟨coord _ 0, by simp⟩

end TauCeti.XPowSubOneExample
