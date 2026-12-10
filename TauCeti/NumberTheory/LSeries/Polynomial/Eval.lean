/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.NumberTheory.ArithmeticFunction.OfPowerSeries

/-!
# Polynomials in `q^(-s)` as Dirichlet series

For `q > 1`, Mathlib's `ArithmeticFunction.ofPowerSeries q` sends a power series `∑ cᵢ Xⁱ` to the
arithmetic function with value `cᵢ` at `q^i` and `0` off the powers of `q`: the coefficients of
the Dirichlet series `∑ cᵢ (q^i)^(-s)`. For a polynomial `P` this Dirichlet series is a finite
sum, so it converges absolutely everywhere, and its value is `P(q^(-s))`. For instance, the Euler
factor `1 - a p^(-s) + b p^(-2s)` at a prime `p` is the L-series of
`ofPowerSeries p (1 - a X + b X²)`. (For `q ≤ 1` Mathlib sets `ofPowerSeries q P` to the function
with value `P(0)` at `1` and `0` elsewhere, whose L-series is the constant `P(0)`.)

## Main results

* `TauCeti.LSeries.LSeries_ofPowerSeries_coe`: the L-series of `ofPowerSeries q P` is `P(q^(-s))`,
  for `q > 1`.
* `TauCeti.LSeries.LSeriesSummable_ofPowerSeries_coe`: it converges absolutely everywhere.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series and
  Euler products.
-/

public section

open ArithmeticFunction Polynomial
open scoped LSeries.notation

namespace TauCeti.LSeries

/-- The L-series of `ofPowerSeries q P` is `P(q^(-s))`, for a polynomial `P` and `q > 1`: its terms
are `cᵢ (q^i)^(-s)` at the powers `q^i` and `0` elsewhere. -/
theorem LSeries_ofPowerSeries_coe {q : ℕ} (hq : 1 < q) (P : ℂ[X]) (s : ℂ) :
    LSeries ↗(ofPowerSeries q (P : PowerSeries ℂ)) s = P.eval ((q : ℂ) ^ (-s)) := by
  have hterm (i : ℕ) : LSeries.term ↗(ofPowerSeries q (P : PowerSeries ℂ)) s (q ^ i) =
      P.coeff i * ((q : ℂ) ^ (-s)) ^ i := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ (by omega)), ofPowerSeries_apply_pow hq,
      Polynomial.coeff_coe, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      ← Complex.cpow_nat_mul, mul_neg, Complex.cpow_neg, div_eq_mul_inv]
  rw [LSeries, ← (Nat.pow_right_injective hq).tsum_eq fun n hn ↦ ?_, eval_eq_sum, sum_def]
  · simp_rw [hterm]
    exact tsum_eq_sum fun i hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
  · -- the terms vanish off the powers of `q`
    have h0 : n ≠ 0 := fun h ↦ hn (by simp [h])
    rw [Function.mem_support, LSeries.term_of_ne_zero h0] at hn
    exact support_ofPowerSeries_subset q _ (div_ne_zero_iff.mp hn).1

/-- The L-series of `ofPowerSeries q P` converges absolutely everywhere, for a polynomial `P`: its
terms vanish off the finitely many powers `q^i` with `cᵢ ≠ 0`. -/
theorem LSeriesSummable_ofPowerSeries_coe (q : ℕ) (P : ℂ[X]) (s : ℂ) :
    LSeriesSummable ↗(ofPowerSeries q (P : PowerSeries ℂ)) s := by
  refine summable_of_ne_finset_zero (s := P.support.image (q ^ ·)) fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, div_eq_zero_iff]
  refine .inl (by_contra fun h ↦ ?_)
  obtain ⟨i, rfl⟩ := support_ofPowerSeries_subset q _ h
  dsimp only at hn hn0 h
  -- the coefficients `cⱼ` with `q ^ j = q ^ i` vanish
  have hi (j : ℕ) (hj : q ^ j = q ^ i) : P.coeff j = 0 :=
    Polynomial.notMem_support_iff.mp fun hj' ↦ hn (Finset.mem_image.mpr ⟨j, hj', hj⟩)
  refine h ?_
  rcases lt_or_ge 1 q with hq | hq
  · rw [ofPowerSeries_apply_pow hq, Polynomial.coeff_coe, hi i rfl]
  -- for `q ≤ 1` the nonzero power `q ^ i` is `1`, where the value is the constant coefficient
  have h1 : q ^ i = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · rcases i with _ | i
      · rfl
      · exact absurd (zero_pow (Nat.succ_ne_zero i)) hn0
    · exact one_pow i
  rw [h1, ofPowerSeries_apply_one, Polynomial.constantCoeff_coe, hi 0 (by rw [h1, pow_zero])]

end TauCeti.LSeries
