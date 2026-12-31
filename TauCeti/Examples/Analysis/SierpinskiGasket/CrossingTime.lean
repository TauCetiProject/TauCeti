/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Scaled

import TauCeti.Probability.GaltonWatson.Process

/-!
# The crossing times of the level graphs of the Sierpiński gasket: worked values

Worked values for the crossing time `τ_n` of the level-`n` graph of the Sierpiński gasket by the
walk started at `p₀`, from its description as generation `n` of a Galton–Watson process
(`TauCeti.SierpinskiGasket.map_crossingTime`).

* *Probabilities.* `ℙ(τ₂ = 4) = 1/64`, `ℙ(τ₂ = 5) = 3/128`, `ℙ(τ₂ = 6) = 15/512` and
  `ℙ(τ₃ = 8) = 1/16384`.
* *Mean and variance.* `(1, 0)`, `(5, 12)`, `(25, 360)` and `(125, 9300)` for `n = 0, 1, 2, 3`. If
  the number of level-one crossings that make up `τ₂` were always equal to its mean `5`, the
  variance would be `60` and not `360` (`variance_gwKernel_crossingLaw_five`).
* *Second moments of `τ_n / 5 ^ n`.* `1`, `37/25`, `197/125` and `997/625` for `n = 0, 1, 2, 3`,
  below the limit `8/5` of `1 + (3/5) (1 - 5 ^ (-n))`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, Proposition 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.SierpinskiGasket TauCeti.Probability

namespace TauCeti.Examples.SierpinskiGasketCrossingTime

/-! ### Probabilities -/

/-- `ℙ(τ₂ = 4) = 1/64`, `ℙ(τ₂ = 5) = 3/128` and `ℙ(τ₂ = 6) = 15/512`. -/
theorem walkLaw_two_real_crossingTime_values :
    (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (4 : ℕ)} = 1 / 64 ∧
      (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (5 : ℕ)} = 3 / 128 ∧
      (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (6 : ℕ)} = 15 / 512 := by
  have h0 : crossingLaw.real {0} = 0 := by simp [measureReal_def]
  have h1 : crossingLaw.real {1} = 0 := by simp [measureReal_def]
  have h2 := crossingLaw_real_singleton_add_two 0
  have h3 := crossingLaw_real_singleton_add_two 1
  have k4 := gwKernel_crossingLaw_real_singleton 2 0
  have k5 := gwKernel_crossingLaw_real_singleton 2 1
  have k6 := gwKernel_crossingLaw_real_singleton 2 2
  have l6 := gwKernel_crossingLaw_real_singleton 3 0
  norm_num [Nat.choose] at h2 h3 k4 k5 k6 l6
  simp only [walkLaw_real_crossingTime_eq, gwKernel_pow_succ_crossingLaw_real_singleton 1 1,
    pow_one, Measure.gwKernel_one]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, k4, k5, k6, l6]

/-- `ℙ(τ₃ = 8) = 1/16384`: the crossing of the level-three graph in the least number of steps. -/
theorem walkLaw_three_real_crossingTime_eq_eight :
    (walkLaw 3 (cornerVertex 3 0)).real {ω | crossingTime 3 ω = (8 : ℕ)} = 1 / 16384 := by
  have hlt (c : ℕ) (hc : c < 4) : ((crossingLaw.gwKernel ^ 2) 1).real {c} = 0 := by
    refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (ae_two_pow_mul_le_gwKernel_pow_crossingLaw 2 1)))
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
    omega
  have h4 := walkLaw_two_real_crossingTime_values.1
  rw [walkLaw_real_crossingTime_eq] at h4
  have k8 := gwKernel_crossingLaw_real_singleton 4 0
  norm_num at k8
  rw [walkLaw_real_crossingTime_eq, gwKernel_pow_succ_crossingLaw_real_singleton 2 1]
  norm_num [Finset.sum_range_succ, hlt, h4, k8]

/-! ### Mean and variance -/

/-- The means of the crossing times of levels `0` to `3` are `1`, `5`, `25` and `125`. -/
theorem integral_crossingTime_values :
    (fun n : Fin 4 ↦
      ∫ ω, (((crossingTime n ω).untopD 0 : ℕ) : ℝ) ∂walkLaw n (cornerVertex n 0)) =
      ![1, 5, 25, 125] := by
  ext n
  rw [integral_crossingTime]
  fin_cases n <;> norm_num

/-- The variances of the crossing times of levels `0` to `3` are `0`, `12`, `360` and `9300`. -/
theorem variance_crossingTime_values :
    (fun n : Fin 4 ↦
      Var[fun ω ↦ (((crossingTime n ω).untopD 0 : ℕ) : ℝ); walkLaw n (cornerVertex n 0)]) =
      ![0, 12, 360, 9300] := by
  ext n
  rw [variance_crossingTime]
  fin_cases n <;> norm_num

/-- A fixed number of `5` level-one crossings has variance `60`, not the variance `360` of `τ₂`: the
number of level-one crossings that make up `τ₂` is random. -/
theorem variance_gwKernel_crossingLaw_five :
    Var[fun k : ℕ ↦ (k : ℝ); crossingLaw.gwKernel 5] = 60 := by
  rw [Measure.variance_gwKernel_apply (memLp_crossingLaw 2), variance_crossingLaw]
  norm_num

/-- The second moments of the scaled crossing times of levels `0` to `3` are `1`, `37/25`,
`197/125` and `997/625`. -/
theorem integral_scaledCrossingTime_sq_values :
    (fun n : Fin 4 ↦ ∫ ω, scaledCrossingTime n ω ^ 2 ∂walkLaw n (cornerVertex n 0)) =
      ![1, 37 / 25, 197 / 125, 997 / 625] := by
  ext n
  rw [integral_scaledCrossingTime_sq]
  fin_cases n <;> norm_num

end TauCeti.Examples.SierpinskiGasketCrossingTime
