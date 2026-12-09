/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.Single

/-!
# Polynomials in `q^(-s)` as Dirichlet series

For a natural number `q` and a polynomial `P = ∑ cᵢ Xⁱ`, the arithmetic function
`ArithmeticFunction.polyCoeff q P` has the value `cᵢ` at `q^i` and vanishes off the powers of `q`
(for `q > 1`). Its L-series is the Dirichlet polynomial `∑ cᵢ (q^i)^(-s) = P(q^(-s))`, which
converges everywhere. For instance, the Euler factor `1 - a p^(-s) + b p^(-2s)` at a prime `p` is
the L-series of `polyCoeff p (1 - a X + b X²)`.

## Main definitions

* `ArithmeticFunction.polyCoeff`: the coefficients of the Dirichlet series `P(q^(-s))`.

## Main results

* `ArithmeticFunction.polyCoeff_apply_pow`: `polyCoeff q P` has the value `P.coeff i` at `q^i`,
  for `q > 1`.
* `ArithmeticFunction.support_polyCoeff_subset`: it is supported on the powers of `q`.
* `ArithmeticFunction.polyCoeff_ne_zero`: it is nonzero for `P ≠ 0` and `q > 1`.
* `ArithmeticFunction.LSeries_polyCoeff`, `ArithmeticFunction.LSeriesSummable_polyCoeff`: its
  L-series is `P(q^(-s))` for `q ≠ 0`, and converges everywhere.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series and
  Euler products.
-/

public section

open Polynomial
open scoped LSeries.notation

namespace ArithmeticFunction

variable {R : Type*} [Semiring R]

/-- The coefficients of the Dirichlet series `∑ cᵢ (q^i)^(-s)`, the polynomial `P = ∑ cᵢ Xⁱ` at
`X = q^(-s)`: the value `cᵢ` at `q^i` and `0` off the powers of `q`. -/
noncomputable def polyCoeff (q : ℕ) (P : R[X]) : ArithmeticFunction R :=
  toArithmeticFunction (∑ i ∈ P.support, Pi.single (q ^ i) (P.coeff i))

/-- The value of `polyCoeff q P` at `q ^ i` is the coefficient of `Xⁱ` in `P`, for `q > 1`. -/
theorem polyCoeff_apply_pow {q : ℕ} (hq : 1 < q) (P : R[X]) (i : ℕ) :
    polyCoeff q P (q ^ i) = P.coeff i := by
  rw [polyCoeff, TauCeti.toArithmeticFunction_apply _ (pow_ne_zero _ (by omega)),
    Finset.sum_apply]
  simp_rw [Pi.single_apply, (Nat.pow_right_injective hq).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hi).symm

/-- `polyCoeff q P` is supported on the powers of `q`. -/
theorem support_polyCoeff_subset (q : ℕ) (P : R[X]) :
    Function.support (polyCoeff q P) ⊆ Set.range (q ^ ·) := fun n hn ↦ by
  by_contra h
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hn (by simp)
  refine hn ?_
  rw [polyCoeff, TauCeti.toArithmeticFunction_apply _ hn0, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun e ↦ h ⟨i, e.symm⟩) _

/-- `polyCoeff q P` is nonzero for `q > 1` and `P ≠ 0`. -/
theorem polyCoeff_ne_zero {q : ℕ} (hq : 1 < q) {P : R[X]} (hP : P ≠ 0) : polyCoeff q P ≠ 0 := by
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
  exact fun h ↦ Polynomial.mem_support_iff.mp hi (by
    rw [← polyCoeff_apply_pow hq P i, h, zero_apply])

/-- The L-series of `polyCoeff q P` is `P(q^(-s))`, for `q ≠ 0`. -/
theorem LSeries_polyCoeff {q : ℕ} (hq : q ≠ 0) (P : ℂ[X]) (s : ℂ) :
    LSeries ↗(polyCoeff q P) s = P.eval ((q : ℂ) ^ (-s)) := by
  rw [polyCoeff, LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) s,
    LSeries_sum fun _ _ ↦ LSeriesSummable_pi_single _ _ s, eval_eq_sum, sum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LSeries_pi_single (pow_ne_zero _ hq), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

/-- The L-series of `polyCoeff q P` converges absolutely everywhere. -/
theorem LSeriesSummable_polyCoeff (q : ℕ) (P : ℂ[X]) (s : ℂ) :
    LSeriesSummable ↗(polyCoeff q P) s :=
  (LSeriesSummable_congr s fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn).mpr
    (LSeriesSummable.sum fun _ _ ↦ LSeriesSummable_pi_single _ _ s)

end ArithmeticFunction
