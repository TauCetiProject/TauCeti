/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.End.PowerSeries

/-!
# Power series in the derivative of a polynomial ring

The derivative `D = d / dX` of a polynomial ring `R[X]` is locally nilpotent: `Dⁿ p = 0` as soon
as `n` exceeds the degree of `p`. Hence every formal power series `φ = ∑ aₖ uᵏ` over `R` acts on
`R[X]` as the operator

`φ (D) p = ∑ₖ aₖ Dᵏ p`,

a finite sum for each polynomial, and `Polynomial.aevalDerivative : R⟦X⟧ →ₐ[R] Module.End R R[X]`
is an algebra homomorphism. On monomials,

`φ (D) Xᵐ = ∑_{k ≤ m} (m! / (m - k)!) aₖ X^(m - k)`.

Over a `ℚ`-algebra this says that `φ (D)` acts on the exponential generating series
`e^(X u) = ∑ₘ Xᵐ uᵐ / m!` by multiplication by `φ (u)`: `φ (D) e^(X u) = φ (u) e^(X u)`,
coefficientwise in `u`. This is `Polynomial.mk_aevalDerivative_coeff_rescale_exp`, proved in
`TauCeti.RingTheory.PowerSeries.AppellPolynomial` with the generating function of the polynomials
`φ (D) Xᵐ`.

These operators appear in the regularization of multiple zeta values, where the comparison
between the shuffle and the stuffle regularizations is the operator `A (D)` attached to the
series `A (u) = exp (∑_{n ≥ 2} (-1)ⁿ ζ(n) uⁿ / n)`.

## Main definitions

* `Polynomial.aevalDerivative`: the algebra homomorphism `φ ↦ φ (d / dX)`.

## Main results

* `Polynomial.aevalDerivative_apply_eq_sum`: `φ (D) p` is the series `∑ aₖ Dᵏ p` truncated at any
  length exceeding the degree of `p`.
* `Polynomial.aevalDerivative_X`: the variable acts as the derivative.
* `Polynomial.derivative_aevalDerivative`: `φ (D)` commutes with the derivative.
* `Polynomial.aevalDerivative_X_pow`: the action on monomials.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §2.
-/

public section

open Finset

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Power series in the derivative.** A formal power series `φ = ∑ aₖ uᵏ` acts on `R[X]` as the
operator `φ (D) p = ∑ₖ aₖ Dᵏ p`, where `D` is the derivative; the sum is finite for each `p`, and
`φ ↦ φ (D)` is an algebra homomorphism. -/
noncomputable def aevalDerivative : PowerSeries R →ₐ[R] Module.End R R[X] :=
  Module.End.locallyNilpotentAeval derivative fun p ↦
    ⟨p.natDegree + 1, by
      rw [_root_.pow_apply_eq_iterate]; exact iterate_derivative_eq_zero p.natDegree.lt_succ_self⟩

/-- `φ (D) p` is the series `∑ aₖ Dᵏ p`, truncated at any length exceeding the degree of `p`. -/
theorem aevalDerivative_apply_eq_sum (φ : PowerSeries R) {p : R[X]} {N : ℕ}
    (hN : p.natDegree < N) :
    aevalDerivative φ p = ∑ k ∈ range N, PowerSeries.coeff k φ • derivative^[k] p := by
  rw [aevalDerivative, Module.End.locallyNilpotentAeval_apply_eq_sum _ _ φ
    (by rw [_root_.pow_apply_eq_iterate]; exact iterate_derivative_eq_zero hN)]
  simp only [_root_.pow_apply_eq_iterate]

/-- The variable acts as the derivative. -/
@[simp]
theorem aevalDerivative_X : aevalDerivative (PowerSeries.X : PowerSeries R) = derivative := by
  rw [aevalDerivative, Module.End.locallyNilpotentAeval_X]

/-- A power series in the derivative commutes with the derivative: `D (φ (D) p) = φ (D) (D p)`. -/
theorem derivative_aevalDerivative (φ : PowerSeries R) (p : R[X]) :
    derivative (aevalDerivative φ p) = aevalDerivative φ (derivative p) := by
  have h := (Commute.all PowerSeries.X φ).map (aevalDerivative (R := R))
  rw [aevalDerivative_X] at h
  exact LinearMap.congr_fun h.eq p

/-- **The action on monomials.** `φ (D) Xᵐ = ∑_{k ≤ m} (m! / (m - k)!) aₖ X^(m - k)`, where
`m! / (m - k)!` is the descending factorial `m.descFactorial k`. -/
theorem aevalDerivative_X_pow (φ : PowerSeries R) (m : ℕ) :
    aevalDerivative φ (X ^ m) =
      ∑ k ∈ range (m + 1), C ((m.descFactorial k : R) * PowerSeries.coeff k φ) * X ^ (m - k) := by
  rw [aevalDerivative_apply_eq_sum φ ((natDegree_X_pow_le m).trans_lt m.lt_succ_self)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [iterate_derivative_X_pow_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul,
    mul_comm (PowerSeries.coeff k φ)]

end CommSemiring

end Polynomial
