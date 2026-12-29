/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Probability.Distributions.BetaBinomial.Complement
import TauCeti.Probability.RandomWalk.ArcsineLaw

/-!
# Examples: the arcsine laws of the simple random walk

For a simple random walk on the integers, the last zero `lastZero ξ (2 * n)` and the time spent
positive `timePositive ξ (2 * n)` share the discrete arcsine law:

* Up to time `4`, both take the values `0`, `2` and `4` with probabilities `3 / 8`, `1 / 4` and
  `3 / 8`, and vanish on the odd values `1` and `3`.
* Up to time `14`, the last zero is at most `7` with probability `1 / 2`, by symmetry of the
  discrete arcsine law about `7`.
* In the limit, the last zero falls in the first half of the time interval with probability
  `1 / 2`, but already in the first quarter with probability `1 / 3`, more than the `1 / 4` a
  uniform law would give. The time spent positive has the same limits.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Lemma 4.9.4 and Theorems 4.9.5 and 4.9.6.
-/

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- Up to time `4`, the last zero takes the values `0`, `2`, `4` with probabilities `3 / 8`,
`1 / 4`, `3 / 8`, and never takes odd values. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | lastZero ξ 4 ω = 0} = 3 / 8 ∧
      P {ω | lastZero ξ 4 ω = 1} = 0 ∧
      P {ω | lastZero ξ 4 ω = 2} = 1 / 4 ∧
      P {ω | lastZero ξ 4 ω = 3} = 0 ∧
      P {ω | lastZero ξ 4 ω = 4} = 3 / 8 := by
  have heven (k : ℕ) (hk : k ≤ 2) :
      P {ω | lastZero ξ 4 ω = 2 * k} =
        k.centralBinom / 4 ^ k * ((2 - k).centralBinom / 4 ^ (2 - k)) :=
    h.measure_lastZero_eq_centralBinom (n := 2) hk
  have hodd (m : ℕ) (hm : ¬ Even m) : P {ω | lastZero ξ 4 ω = m} = 0 :=
    measure_mono_null (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact fun he ↦ hm (hω ▸ he)) (ae_iff.1 (h.ae_even_lastZero 4))
  refine ⟨?_, hodd 1 (by decide), ?_, hodd 3 (by decide), ?_⟩
  · refine (heven 0 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]
  · refine (heven 1 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]
  · refine (heven 2 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]

/-- Up to time `4`, the time spent positive takes the values `0`, `2`, `4` with probabilities
`3 / 8`, `1 / 4`, `3 / 8`, and never takes odd values. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | timePositive ξ 4 ω = 0} = 3 / 8 ∧
      P {ω | timePositive ξ 4 ω = 1} = 0 ∧
      P {ω | timePositive ξ 4 ω = 2} = 1 / 4 ∧
      P {ω | timePositive ξ 4 ω = 3} = 0 ∧
      P {ω | timePositive ξ 4 ω = 4} = 3 / 8 := by
  have heven (k : ℕ) (hk : k ≤ 2) :
      P {ω | timePositive ξ 4 ω = 2 * k} =
        k.centralBinom / 4 ^ k * ((2 - k).centralBinom / 4 ^ (2 - k)) :=
    h.measure_timePositive_eq_centralBinom (n := 2) hk
  have hodd (m : ℕ) (hm : ¬ Even m) : P {ω | timePositive ξ 4 ω = m} = 0 := by
    rw [(h.hasLaw_timePositive 2).measure_eq (p := fun j ↦ j = m) (measurableSet_singleton m),
      show {x : ℕ | x = m} = {m} from rfl,
      Measure.map_apply (measurable_const_mul 2) (measurableSet_singleton m)]
    have hpre : (2 * · : ℕ → ℕ) ⁻¹' {m} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
        exact hm ⟨k, by omega⟩
    simp [hpre]
  refine ⟨?_, hodd 1 (by decide), ?_, hodd 3 (by decide), ?_⟩
  · refine (heven 0 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]
  · refine (heven 1 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]
  · refine (heven 2 (by omega)).trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]

/-- By symmetry of the discrete arcsine law, the last zero up to time `14` is at most `7` with
probability `1 / 2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | lastZero ξ 14 ω ≤ 7} = 1 / 2 := by
  let μ := betaBinomialMeasure 7 (1 / 2) (1 / 2)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_betaBinomialMeasure (by norm_num) (by norm_num) 7
  have hlaw : P {ω | lastZero ξ 14 ω ≤ 7} = μ (Set.Iic 3) := by
    have hmeas := (h.hasLaw_lastZero 7).measure_eq (p := fun j ↦ j ≤ 7) (MeasurableSet.of_discrete)
    rw [show 2 * 7 = 14 by norm_num] at hmeas
    rw [hmeas, Measure.map_apply (measurable_const_mul 2) MeasurableSet.of_discrete]
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic]
    omega
  have hsymm : μ (Set.Iic 3) = μ (Set.Ioi 3) := by
    have hmap := map_sub_betaBinomialMeasure 7 (1 / 2) (1 / 2)
    calc μ (Set.Iic 3)
        = (μ.map fun k ↦ 7 - k) (Set.Iic 3) := by rw [hmap]
      _ = μ ((fun k ↦ 7 - k) ⁻¹' Set.Iic 3) :=
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete
      _ = μ (Set.Ioi 3) := by
            refine measure_congr ?_
            filter_upwards [ae_le_betaBinomialMeasure 7 (1 / 2) (1 / 2)] with k hk
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi]
            omega
  have htwo : 2 * μ (Set.Iic 3) = 1 := by
    have htot := measure_add_measure_compl (μ := μ) (s := Set.Iic 3) MeasurableSet.of_discrete
    rw [measure_univ, Set.compl_Iic, ← hsymm, ← two_mul] at htot
    exact htot
  rw [hlaw]
  refine (ENNReal.mul_right_inj (show (2 : ℝ≥0∞) ≠ 0 by simp)
    (show (2 : ℝ≥0∞) ≠ ∞ by simp)).1 (htwo.trans ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- In the limit, the last zero is in the first half of the time interval with probability `1/2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (lastZero ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 2)}) atTop
      (𝓝 (1 / 2)) := by
  have hsqrt : √(1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hval : 2 / Real.pi * Real.arcsin √(1 / 2) = 1 / 2 := by
    rw [hsqrt, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp
    norm_num
  have hlim := h.tendsto_measureReal_lastZero_le (1 / 2)
  rwa [hval] at hlim

/-- In the limit, the last zero is in the first quarter of the time interval with probability
`1/3`, and the walk is positive for at most a quarter of the time with the same probability. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (lastZero ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 4)}) atTop
      (𝓝 (1 / 3)) ∧
    Tendsto (fun n : ℕ ↦ P.real {ω | (timePositive ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 4)}) atTop
      (𝓝 (1 / 3)) := by
  have hsqrt : √(1 / 4 : ℝ) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have hval : 2 / Real.pi * Real.arcsin √(1 / 4) = 1 / 3 := by
    rw [hsqrt, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp
    norm_num
  have hlast := h.tendsto_measureReal_lastZero_le (1 / 4)
  have hpos := h.tendsto_measureReal_timePositive_le (1 / 4)
  rw [hval] at hlast hpos
  exact ⟨hlast, hpos⟩

end TauCeti.Examples.RandomWalk
