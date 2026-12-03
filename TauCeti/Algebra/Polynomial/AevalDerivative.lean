/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.LinearAlgebra.End.PowerSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal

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
coefficientwise in `u`.

These operators appear in the regularization of multiple zeta values, where the comparison
between the shuffle and the stuffle regularizations is the operator `A (D)` attached to the
series `A (u) = exp (∑_{n ≥ 2} (-1)ⁿ ζ(n) uⁿ / n)`.

## Main definitions

* `Polynomial.aevalDerivative`: the algebra homomorphism `φ ↦ φ (d / dX)`.

## Main results

* `Polynomial.pow_derivative_apply_eq_zero`: `Dⁿ p = 0` when the degree of `p` is less than `n`.
* `Polynomial.aevalDerivative_apply_eq_sum`: `φ (D) p` is the series `∑ aₖ Dᵏ p` truncated at any
  length exceeding the degree of `p`.
* `Polynomial.aevalDerivative_X`: the variable acts as the derivative.
* `Polynomial.aevalDerivative_X_pow`: the action on monomials.
* `Polynomial.mk_aevalDerivative_coeff_rescale_exp`: `φ (D) e^(X u) = φ (u) e^(X u)`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §2.
-/

public section

open Finset

namespace Polynomial

/-- The derivative is locally nilpotent: its `n`-th power kills every polynomial of degree less
than `n`. -/
theorem pow_derivative_apply_eq_zero {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hn : p.natDegree < n) : (derivative ^ n) p = 0 := by
  rw [_root_.pow_apply_eq_iterate, iterate_derivative_eq_zero hn]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Power series in the derivative.** A formal power series `φ = ∑ aₖ uᵏ` acts on `R[X]` as the
operator `φ (D) p = ∑ₖ aₖ Dᵏ p`, where `D` is the derivative; the sum is finite for each `p`, and
`φ ↦ φ (D)` is an algebra homomorphism. -/
noncomputable def aevalDerivative : PowerSeries R →ₐ[R] Module.End R R[X] :=
  Module.End.locallyNilpotentAeval derivative fun p ↦
    ⟨p.natDegree + 1, pow_derivative_apply_eq_zero p.natDegree.lt_succ_self⟩

/-- `φ (D) p` is the series `∑ aₖ Dᵏ p`, truncated at any length exceeding the degree of `p`. -/
theorem aevalDerivative_apply_eq_sum (φ : PowerSeries R) {p : R[X]} {N : ℕ}
    (hN : p.natDegree < N) :
    aevalDerivative φ p = ∑ k ∈ range N, PowerSeries.coeff k φ • derivative^[k] p := by
  rw [aevalDerivative, Module.End.locallyNilpotentAeval_apply_eq_sum _ _ φ
    (pow_derivative_apply_eq_zero hN)]
  simp only [_root_.pow_apply_eq_iterate]

/-- The variable acts as the derivative. -/
@[simp]
theorem aevalDerivative_X : aevalDerivative (PowerSeries.X : PowerSeries R) = derivative := by
  rw [aevalDerivative, Module.End.locallyNilpotentAeval_X]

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

section Rat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Power series in the derivative on the exponential generating series.** Coefficientwise in
`u`, the operator `φ (D)` maps `e^(X u) = ∑ₘ Xᵐ uᵐ / m!` to `φ (u) e^(X u)`. -/
theorem mk_aevalDerivative_coeff_rescale_exp (φ : PowerSeries R) :
    PowerSeries.mk (fun m ↦ aevalDerivative φ
        (PowerSeries.coeff m (PowerSeries.rescale X (PowerSeries.exp R[X])))) =
      PowerSeries.map C φ * PowerSeries.rescale X (PowerSeries.exp R[X]) := by
  -- the coefficients of `e^(X u)` are `Xᵐ / m!`
  have hE (m : ℕ) : PowerSeries.coeff m (PowerSeries.rescale X (PowerSeries.exp R[X])) =
      C (algebraMap ℚ R (1 / m.factorial)) * X ^ m := by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_comm, Polynomial.algebraMap_apply]
  -- `(m! / (m - k)!) / m! = 1 / (m - k)!`
  have hfac {m k : ℕ} (hk : k ≤ m) : (1 / m.factorial : ℚ) * m.descFactorial k =
      1 / (m - k).factorial := by
    have hd : (m.descFactorial k : ℚ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
    rw [← Nat.factorial_mul_descFactorial hk]
    push_cast
    field_simp
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_mk, hE, ← smul_eq_C_mul, map_smul, aevalDerivative_X_pow,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.map C φ) * PowerSeries.coeff j _), smul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hE, PowerSeries.coeff_map, smul_eq_C_mul, ← hfac (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  simp only [map_mul, map_natCast]
  ring

end Rat

end Polynomial
