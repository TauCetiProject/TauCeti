/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.LocalLimit.DeMoivreLaplace
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The local limit theorem for the simple random walk

The position `S_{2n}` of the simple random walk at time `2n` is `2 Bin(2n, 1/2) - 2n`, so the local
de Moivre–Laplace theorem for a fair coin gives the asymptotics of its point probabilities at
distance of order `√n` from the origin. The local limit theorem along general times and with a
Gaussian density as limit is in `TauCeti.Probability.LocalLimit.SimpleRandomWalk`.

## Main results

* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq`:
  if `2 kₙ / √(2n) → x`, then `√(π n) · P(S_{2n} = 2 kₙ) → exp (-x² / 2)`.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq_zero`:
  the return probabilities satisfy `√(π n) · P(S_{2n} = 0) → 1`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.1.2 (p. 114).
-/

public section

open MeasureTheory ProbabilityTheory Filter Real unitInterval
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- **The local limit theorem for the simple random walk.** If `2 kₙ / √(2n) → x`, then
`√(π n) · P(S_{2n} = 2 kₙ) → exp (-x² / 2)`, that is,
`P(S_{2n} = 2 kₙ) ∼ (π n)^(-1/2) exp (-x² / 2)`. -/
theorem IsSimpleRandomWalk.tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq
    (h : IsSimpleRandomWalk P ξ) {k : ℕ → ℤ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ 2 * k n / √(2 * n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ √(π * n) * P.real {ω | partialSum ξ (2 * n) ω = 2 * k n})
      atTop (𝓝 (exp (-x ^ 2 / 2))) := by
  -- `S_{2n} = 2 kₙ` exactly when the walk makes `n + kₙ` up-steps out of `2n`.
  have heq (n : ℕ) : P.real {ω | partialSum ξ (2 * n) ω = 2 * k n} =
      Bin(ℤ, 2 * n, half).real {(n : ℤ) + k n} := by
    rw [← h.measureReal_partialSum_eq_two_mul_sub]
    congr 3 with ω
    push_cast
    ring_nf
  simp_rw [heq]
  exact tendsto_sqrt_mul_map_cast_binomial_two_mul hk

/-- The return probability of the simple random walk satisfies
`√(π n) · P(S_{2n} = 0) → 1`. -/
theorem IsSimpleRandomWalk.tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq_zero
    (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ √(π * n) * P.real {ω | partialSum ξ (2 * n) ω = 0}) atTop (𝓝 1) := by
  simpa using h.tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq (k := 0) (x := 0)
    (by simp)

end TauCeti.Probability
