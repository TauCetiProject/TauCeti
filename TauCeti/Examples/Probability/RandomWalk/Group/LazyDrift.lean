/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Lazy
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# The lazy version of the deterministic walk on `ℤ`

The walk on `ℤ` with step law the point mass at `1` moves one unit to the right at each time, so
for the length `|·|` its speed is `1`. Its lazy version moves to the right or stays put with
probability `1/2` each, so it is at a `Bin(n, 1/2)` position at time `n`, with mean `n / 2`, and its
speed is `1 / 2`. This is lazy halving of the speed (`MeasureTheory.Measure.walkSpeed_lazyStep`) in
a case where the mean length of the lazy walk is known exactly at every time.

The group `ℤ` is written multiplicatively, as `Multiplicative ℤ`, since random walks are defined on
multiplicative monoids.

## Main results

* `TauCeti.Examples.RandomWalk.walkSpeed_dirac_ofAdd_one`: the walk has speed `1`.
* `TauCeti.Examples.RandomWalk.integral_abs_mconvolutionPower_lazyStep_dirac_ofAdd_one`: the lazy
  walk has mean length `n / 2` at time `n`.
* `TauCeti.Examples.RandomWalk.walkSpeed_lazyStep_dirac_ofAdd_one`: the lazy walk has speed `1 / 2`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Lemma 14.19, p. 481.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk

/-- The deterministic walk on `ℤ` with step `1` is at distance `n` from the origin at time `n`. -/
theorem integral_abs_mconvolutionPower_dirac_ofAdd_one (n : ℕ) :
    ∫ g, |(g.toAdd : ℝ)| ∂(dirac (Multiplicative.ofAdd (1 : ℤ))).mconvolutionPower n = n := by
  simp [mconvolutionPower_dirac]

/-- The deterministic walk on `ℤ` with step `1` has speed `1` for the length `|·|`. -/
theorem walkSpeed_dirac_ofAdd_one :
    (dirac (Multiplicative.ofAdd (1 : ℤ))).walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = 1 := by
  have h (n : ℕ) : ((n : ℝ) + 1) / (n + 1) = 1 := div_self (by positivity)
  simp_rw [walkSpeed_def, integral_abs_mconvolutionPower_dirac_ofAdd_one, Nat.cast_succ, h]
  exact ciInf_const

/-- The lazy version of the deterministic walk on `ℤ` with step `1` has mean length exactly `n / 2`
at time `n`, the mean of `Bin(n, 1/2)`. -/
theorem integral_abs_mconvolutionPower_lazyStep_dirac_ofAdd_one (n : ℕ) :
    ∫ g, |(g.toAdd : ℝ)| ∂(dirac (Multiplicative.ofAdd (1 : ℤ))).lazyStep.mconvolutionPower n =
      n / 2 := by
  rw [integral_mconvolutionPower_lazyStep fun k _ ↦ by
    rw [mconvolutionPower_dirac]; exact integrable_dirac (by simp)]
  simp_rw [integral_abs_mconvolutionPower_dirac_ofAdd_one]
  rw [integral_natCast_binomial, unitInterval.coe_half]
  ring

/-- The lazy version of the deterministic walk on `ℤ` with step `1` has speed `1 / 2` for the length
`|·|`. -/
theorem walkSpeed_lazyStep_dirac_ofAdd_one :
    (dirac (Multiplicative.ofAdd (1 : ℤ))).lazyStep.walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) =
      1 / 2 := by
  rw [walkSpeed_lazyStep (measurable_of_countable _) (fun _ ↦ abs_nonneg _)
    (fun x y ↦ by simpa using abs_add_le (x.toAdd : ℝ) y.toAdd) (integrable_dirac (by simp)),
    walkSpeed_dirac_ofAdd_one]

end TauCeti.Examples.RandomWalk
