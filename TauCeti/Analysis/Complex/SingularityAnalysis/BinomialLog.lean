/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.RingTheory.PowerSeries.Binomial.Log

/-!
# The coefficients of `(1 - z) ^ (-α) * log (1 / (1 - z))`

The functions `(1 - z) ^ (-α)`, with Taylor coefficients `Ring.choose (α + n - 1) n`, and their
products with powers of `log (1 / (1 - z))` are the comparison functions of singularity analysis.
With one logarithm the coefficients are still elementary: if `α` is not one of `0, -1, -2, …`, then
on the open unit disc

`(1 - z) ^ (-α) * log (1 / (1 - z)) = ∑ₙ Ring.choose (α + n - 1) n * (∑_{j < n} 1 / (j + α)) * zⁿ`

(`TauCeti.hasSum_one_sub_cpow_mul_log`; Flajolet–Sedgewick, Note VI.8). The sums
`∑_{j < n} 1 / (j + α)` are shifted harmonic numbers; for `α = 1` the coefficient of `zⁿ` is the
harmonic number `1 + 1/2 + ⋯ + 1/n`. At `α = 0` the formula fails: the coefficients of
`log (1 / (1 - z))` are `1 / n`, while `Ring.choose (n - 1) n = 0` for `n ≥ 1`.

The coefficient formula is the formal identity `PowerSeries.mk_multichoose_mul_mk_natCast_inv`, and
the convergence is that of the Cauchy product of two absolutely convergent series.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Notes VI.7 and VI.8, p. 389.
-/

public section

open Complex Metric

namespace TauCeti

/-- **The coefficients of `(1 - z) ^ (-α) * log (1 / (1 - z))`** (Flajolet–Sedgewick, Note VI.8):
if `α` is not one of `0, -1, -2, …`, the `n`-th Taylor coefficient is
`Ring.choose (α + n - 1) n * ∑_{j < n} 1 / (j + α)`, and the series converges to the function on the
open unit disc. Here `log (1 / (1 - z))` is written `-log (1 - z)`. -/
theorem hasSum_one_sub_cpow_mul_log {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (α + n - 1) n *
        (∑ j ∈ Finset.range n, (j + α)⁻¹) * z ^ n)
      ((1 - z) ^ (-α) * -log (1 - z)) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hP := hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := α) hz'
  have hL := hasSum_taylorSeries_neg_log hz'
  have hprod := (summable_norm_sum_mul_antidiagonal_of_summable_norm hP.summable.norm
    hL.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.summable.norm hL.summable.norm,
    hP.tsum_eq, hL.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (PowerSeries.mk_multichoose_mul_mk_natCast_inv hα)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcoeff
  rw [← Ring.multichoose_eq, ← hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

end TauCeti
