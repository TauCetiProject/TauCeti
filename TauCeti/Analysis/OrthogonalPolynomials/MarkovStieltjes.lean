/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Polynomial.StepInterpolation

/-!
# The Markov–Stieltjes inequalities

Let `μ` be an orthogonality measure with zeros `x_0 < ⋯ < x_{n-1}` of the monic orthogonal
polynomial `p_n` and Christoffel numbers `w_i`. For every node `x_j`, the inequalities give
`Σ_{i<j} w_i ≤ μ((-∞, x_j))` and `μ((-∞, x_j]) ≤ Σ_{i≤j} w_i`. No bounded support is needed.

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.integral_eq_sum_filter_christoffelNumber`:
  Gauss quadrature of a polynomial of degree less than `2n` whose values at the nodes are the
  indicator of a set of indices.
* `TauCeti.OrthogonalPolynomials.markov_stieltjes`: the Markov–Stieltjes inequalities.

## Implementation notes

For the inequalities, the polynomials of degree at most `2n - 2` that interpolate the indicators
of `(-∞, x_j)` and `(-∞, x_j]` at the nodes and lie below, respectively above, them on all of `ℝ`
(`Polynomial.exists_step_minorant`, `Polynomial.exists_step_majorant`) are integrated exactly by
the Gauss rule.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean` (`markov_stieltjes_inequalities`).

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.4, p. 254.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- Gauss quadrature of a polynomial `q` of degree less than `2n` whose values at the zeros of
`monic μ n` are `1` on the indices in `S` and `0` elsewhere: `∫ q dμ = Σ_{i ∈ S} w_i`. -/
theorem IsOrthogonalityMeasure.integral_eq_sum_filter_christoffelNumber
    (hμ : IsOrthogonalityMeasure μ) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n)
    (S : Fin n → Prop) [DecidablePred S]
    (hv : ∀ i, q.eval (zeros μ n i) = if S i then 1 else 0) :
    ∫ x, q.eval x ∂μ = ∑ i ∈ univ.filter S, christoffelNumber μ n i := by
  rw [hμ.integral_eq_sum_christoffelNumber hq, sum_filter]
  exact sum_congr rfl fun i _ => by rw [hv, mul_ite, mul_one, mul_zero]

/-- **The Markov–Stieltjes inequalities** (Andrews–Askey–Roy, Theorem 5.4.4). For an
orthogonality measure `μ`, the zeros `x_i` of `monic μ n` and the Christoffel numbers `w_i`,
`Σ_{i<j} w_i ≤ μ((-∞, x_j))` and `μ((-∞, x_j]) ≤ Σ_{i≤j} w_i` for every node `x_j`. -/
theorem markov_stieltjes (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (j : Fin n) :
    ∑ i ∈ univ.filter (· < j), christoffelNumber μ n i ≤ μ.real (Set.Iio (zeros μ n j)) ∧
      μ.real (Set.Iic (zeros μ n j)) ≤ ∑ i ∈ univ.filter (· ≤ j), christoffelNumber μ n i := by
  have := hμ.isFiniteMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  have hx := hμ.zeros_strictMono (m + 1)
  obtain ⟨p, hpdeg, hpv, hp⟩ := exists_step_minorant hx j
  obtain ⟨q, hqdeg, hqv, hq⟩ := exists_step_majorant hx j
  constructor
  · rw [← hμ.integral_eq_sum_filter_christoffelNumber (by omega) _ hpv,
      ← integral_indicator_one measurableSet_Iio]
    refine integral_mono (hμ.integrable_eval p) ((integrable_const 1).indicator measurableSet_Iio)
      fun t => ?_
    simpa only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply] using hp t
  · rw [← hμ.integral_eq_sum_filter_christoffelNumber (by omega) _ hqv,
      ← integral_indicator_one measurableSet_Iic]
    refine integral_mono ((integrable_const 1).indicator measurableSet_Iic) (hμ.integrable_eval q)
      fun t => ?_
    simpa only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply] using hq t

end TauCeti.OrthogonalPolynomials
