/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Jump.MaxJump
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.InfinitelyDivisible.Poisson

/-!
# Examples of the largest jump of a Lévy process

* For a Poisson process of rate `l`, the largest jump on `[0, t]` is at most `r` with probability
  `exp (-l t)` if `0 ≤ r < 1`, and with probability `1` if `r ≥ 1`. So its law has an atom at `1`
  for `l t > 0`, and `TauCeti.IsLevyProcessInLaw.ae_maxJump_ne` needs its hypothesis on the Lévy
  measure.
* A Lévy process with normal law at time `1` has no jump almost surely.
* The largest absolute jump of the Cauchy process on `[0, 1]` is at most `r > 0` with probability
  `exp (-2 / (π r))`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

public section

namespace TauCeti.Examples.LevyProcessMaxJump

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}

/-- **Poisson process.** The largest jump on `[0, t]` is at most `r ∈ [0, 1)` exactly when there is
no jump, which has probability `exp (-l t)`. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {l : ℝ≥0}
    (hY1 : P.map (fun ω ↦ Y ω 1) = (poissonMeasure l).map (Nat.cast : ℕ → ℝ)) (t : ℝ≥0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    P {ω | (Y ω).maxJump t ≤ r} = ENNReal.expNeg (l * t) := by
  rw [hY.measure_maxJump_le (hasLevyTriplet_poisson_iff.2 hY1) t hr0]
  simp [hr, mul_comm]

/-- **Poisson process.** The largest jump is almost surely at most `1`. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {l : ℝ≥0}
    (hY1 : P.map (fun ω ↦ Y ω 1) = (poissonMeasure l).map (Nat.cast : ℕ → ℝ)) (t : ℝ≥0) {r : ℝ}
    (hr : 1 ≤ r) : P {ω | (Y ω).maxJump t ≤ r} = 1 := by
  rw [hY.measure_maxJump_le (hasLevyTriplet_poisson_iff.2 hY1) t (zero_le_one.trans hr)]
  simp [hr.not_gt]

/-- **Normal law at time `1`.** Such a Lévy process has no jump on `[0, t]` almost surely. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {m : ℝ} {v : ℝ≥0}
    (hY1 : P.map (fun ω ↦ Y ω 1) = gaussianReal m v) (t : ℝ≥0) :
    P {ω | (Y ω).maxJump t ≤ 0} = 1 := by
  rw [hY.measure_maxJump_le (hY1 ▸ hasLevyTriplet_gaussianReal m v) t le_rfl]
  simp

/-- **Cauchy process.** The largest absolute jump on `[0, 1]` is at most `r > 0` with probability
`exp (-2 / (π r))`. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hY1 : P.map (fun ω ↦ Y ω 1) = cauchyMeasure 0 1) {r : ℝ} (hr : 0 < r) :
    P.real {ω | (Y ω).maxJump 1 ≤ r} = Real.exp (-(2 / (Real.pi * r))) := by
  have hstable : P.map (fun ω ↦ Y ω 1) = stableMeasure 1 0 1 0 := by simp [hY1]
  rw [hY.measureReal_maxJump_le_of_stableMeasure hstable 1 hr, stableTailConstant_one]
  simp [div_eq_mul_inv, mul_assoc, mul_comm r⁻¹]

end TauCeti.Examples.LevyProcessMaxJump
