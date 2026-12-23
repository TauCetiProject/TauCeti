/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse

/-!
# Infinitely divisible laws on the half-line

A law `μ` with Lévy–Khintchine triplet `T = (b, σ², ν)` is carried by `[0, ∞)` when

* there is no Gaussian part, `σ² = 0`;
* the Lévy measure `ν` is carried by `[0, ∞)`, hence by `(0, ∞)` since `ν {0} = 0`;
* `ν` integrates `min 1 x`, so the jumps have bounded variation;
* the drift `b - ∫_{(0, 1]} x dν` left once the small jumps are no longer compensated is
  nonnegative.

These are the triplets of the laws of subordinators, the Lévy processes with nondecreasing paths.
Under the four conditions the Laplace exponent `ψ_T(s)` of the triplet is minus the subordinator
Laplace exponent `TauCeti.laplaceExponent` (`TauCeti.tripletLogLaplace_eq_of_integrable_min_one`),
which is nonnegative for `s ≥ 0` by the Bernstein form of the Lévy–Khintchine formula
(`TauCeti.laplaceExponent_eq_bernsteinLevyKhintchineExponent`), so `ψ_T(s) ≤ 0` for `s ≥ 0`.
Now `ψ_T` is also the Laplace exponent of `μ` on `[0, ∞)` (`TauCeti.HasLevyTriplet.logLaplace_eq`),
which would tend to `+∞` if `μ` charged `(-∞, 0)` (`TauCeti.tendsto_logLaplace_atTop`, by
Chernoff's bound). So `μ` does not charge `(-∞, 0)`.

The four conditions are also necessary; that converse is not proved here.

## Main results

* `TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero`: a law whose triplet satisfies the four
  conditions does not charge `(-∞, 0)`.

## References

* A. Klenke, *Probability Theory*, 3rd ed., Universitext, Springer, 2020, Theorem 16.14.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.5(ii).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 24.11.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- **Infinitely divisible laws on the half-line.** A law whose triplet `(b, σ², ν)` has `σ² = 0`,
`ν` carried by `[0, ∞)` and integrating `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0`, does not charge
`(-∞, 0)`. -/
theorem HasLevyTriplet.measure_Iio_zero_eq_zero (h : HasLevyTriplet μ T)
    (hσ : T.gaussVar = 0) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) : μ (Iio 0) = 0 := by
  -- Under the four conditions `ψ_T(s) ≤ 0` for `s ≥ 0`.
  have hψ {s : ℝ} (hs : 0 ≤ s) : tripletLogLaplace T s ≤ 0 := by
    rw [tripletLogLaplace_eq_of_integrable_min_one hν hint hs, hσ, NNReal.coe_zero, zero_mul,
      zero_div, zero_sub, neg_nonpos, laplaceExponent_eq_bernsteinLevyKhintchineExponent T hν s,
      bernsteinLevyKhintchineExponent_apply]
    exact add_nonneg (add_nonneg le_rfl (mul_nonneg hb hs)) (bernsteinLevyJumpExponent_nonneg _ hs)
  -- A law charging `(-∞, 0)` would have a Laplace exponent tending to `+∞`.
  by_contra hneg
  obtain ⟨s, hgt, hs⟩ := (((tendsto_logLaplace_atTop
    (fun s hs ↦ h.integrable_exp_neg_mul hν hs) hneg).eventually_gt_atTop 0).and
    (eventually_ge_atTop 0)).exists
  rw [h.logLaplace_eq hν hs] at hgt
  exact (hψ hs).not_gt hgt

end TauCeti
