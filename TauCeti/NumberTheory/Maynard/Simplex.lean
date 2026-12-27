/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import TauCeti.Analysis.SpecialFunctions.Gamma.Dirichlet.PowerSum
import TauCeti.Algebra.Order.Antidiag.Support

/-!
# Maynard's simplex identity with the constant term

For the power sum `Pⱼ(t) = ∑ i, t i ^ j`, expand `Pⱼ(t)^b` and collect the
terms with exactly `r` positive exponents. When `b = 0`, the only term has
`r = 0`. Thus the sum in Lemma 8.1 should include the empty composition.
For instance the integral at `k = 5`, `a = 2`, `b = 0` equals `2! / 7! = 1/2520`.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Lemma 8.1 and (8.6), p. 409.
-/

public section

open Finset Finset.Nat MeasureTheory

namespace TauCeti.SieveMaynard

/-- Maynard's factor `G_{b,j}(k)` at natural `k`, including the empty support. -/
@[expose] def maynardG (b j k : ℕ) : ℚ :=
  b.factorial * ∑ r ∈ range (b + 1), (k.choose r : ℚ) *
    ∑ v ∈ antidiagonalTuple r b with ∀ i, 0 < v i,
      ∏ i, ((j * v i).factorial : ℚ) / (v i).factorial

/-- At exponent zero the empty composition has weight one in all dimensions. -/
@[simp] theorem maynardG_zero (j k : ℕ) : maynardG 0 j k = 1 := by
  simp [maynardG, antidiagonalTuple_zero_right]

/-- The exact correction to the printed sum over positive support sizes. -/
theorem maynardG_eq_correction_add (b j k : ℕ) :
    maynardG b j k = (if b = 0 then 1 else 0) + b.factorial *
      ∑ r ∈ range b, (k.choose (r + 1) : ℚ) *
        ∑ v ∈ antidiagonalTuple (r + 1) b with ∀ i, 0 < v i,
          ∏ i, ((j * v i).factorial : ℚ) / (v i).factorial := by
  cases b with
  | zero => simp
  | succ b =>
    rw [maynardG, sum_range_succ']
    simp

/-- The simplex moment in the support-size form of Maynard's Lemma 8.1.
This also holds for dimension zero and for a constant power sum. -/
theorem integral_coordinateSimplex_powerSum (k a j b : ℕ) :
    ∫ t in coordinateSimplex (Fin k), (1 - ∑ i, t i) ^ a * (∑ i, t i ^ j) ^ b =
      a.factorial / ((k + a + j * b).factorial : ℝ) * maynardG b j k := by
  have h := integral_coordinateSimplex_weightedPowerSum (fun _ : Fin k ↦ 1) a j b
  simp only [one_mul, one_pow] at h
  rw [h, sum_antidiagonalTuple_prod_eq_sum_choose
    (fun n ↦ ((j * n).factorial : ℝ) / n.factorial), maynardG]
  push_cast
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_pow, mul_one]
  ring

end TauCeti.SieveMaynard
