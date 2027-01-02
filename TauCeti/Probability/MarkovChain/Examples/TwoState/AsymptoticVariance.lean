/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState.TransitionMatrix
import TauCeti.Probability.Moments.Variance

/-!
# The asymptotic variance of the two-state chain

For the chain `twoStateChain a b` on `Bool`, which moves from `false` to `true` with probability
`a` and back with probability `b`, and its equilibrium law `π = twoStateEquilibrium a b`, the
Poisson equation `g - P g = f - E_π f` and the asymptotic variance
`ProbabilityTheory.Kernel.asymptoticVariance` are explicit. For an irreducible finite chain the
asymptotic variance is the variance of the Gaussian limit of the normalized centred sums
`n^(-1/2) ∑_{j < n} (f (X j) - E_π f)` (Gordin's central limit theorem), so these formulas give
that limit variance for the two-state chain.

* `TauCeti.Probability.twoStateChain_sub_transitionMatrix_mulVec_eq`: for `a + b ≠ 0`, the
  function equal to `(f false - f true) / (a + b)` at `false` and to `0` at `true` solves the
  Poisson equation.
* `TauCeti.Probability.twoStateChain_asymptoticVariance`: the asymptotic variance of `f` is
  `a b (2 - a - b) / (a + b) ^ 3 (f false - f true) ^ 2`. For the indicator of `false` it is
  `a b (2 - a - b) / (a + b) ^ 3`, and for the switching chain `a = b = 1` it vanishes.

## Implementation notes

The asymptotic variance is computed through the Poisson formula
`ProbabilityTheory.Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq`, whose
invertibility hypothesis is supplied by
`TauCeti.Probability.isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff`.
When `a = b = 0` the equilibrium law is the point mass at `false`, the centred function vanishes
`π`-almost everywhere, and both sides of the formula are `0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable (a b : unitInterval)

/-- **The Poisson equation of the two-state chain.** When `a + b ≠ 0`, the function equal to
`(f false - f true) / (a + b)` at `false` and to `0` at `true` solves the Poisson equation
`g - P g = f - E_π f` for the equilibrium law `π`. -/
theorem twoStateChain_sub_transitionMatrix_mulVec_eq (hab : (a : ℝ) + b ≠ 0) (f : Bool → ℝ) :
    (fun x => bif x then 0 else (f false - f true) / (a + b)) -
        (twoStateChain a b).transitionMatrix *ᵥ
          (fun x => bif x then 0 else (f false - f true) / (a + b)) =
      f - fun _ => ∫ x, f x ∂twoStateEquilibrium a b := by
  rw [integral_fintype Integrable.of_finite]
  funext x
  cases x <;>
  · simp [twoStateEquilibrium_real_false_of_add_ne_zero a b hab]
    field_simp
    ring

/-- **The asymptotic variance of the two-state chain.** For the chain that moves from `false` to
`true` with probability `a` and back with probability `b`, and its equilibrium law, the asymptotic
variance of `f` is `a b (2 - a - b) / (a + b) ^ 3 (f false - f true) ^ 2`. When `a = b = 0` both
sides vanish. -/
@[simp]
theorem twoStateChain_asymptoticVariance (f : Bool → ℝ) :
    (twoStateChain a b).asymptoticVariance (twoStateEquilibrium a b) f =
      a * b * (2 - a - b) / (a + b) ^ 3 * (f false - f true) ^ 2 := by
  by_cases hab : (a : ℝ) + b = 0
  · -- The identity chain: the equilibrium law is the point mass at `false`, where `f` is centred.
    have ha : (a : ℝ) = 0 := by linarith [unitInterval.nonneg a, unitInterval.nonneg b]
    simp [Kernel.asymptoticVariance_def, TauCeti.variance_fintype,
      integral_fintype Integrable.of_finite, ha]
  · rw [Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq
      (twoStateChain_invariant_twoStateEquilibrium a b)
      ((isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff a b).mpr hab)
      (twoStateChain_sub_transitionMatrix_mulVec_eq a b hab f)]
    simp [twoStateEquilibrium_real_false_of_add_ne_zero a b hab]
    field_simp
    ring

end TauCeti.Probability
