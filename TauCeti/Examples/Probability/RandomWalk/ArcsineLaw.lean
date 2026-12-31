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
# Values of the arcsine laws

Up to time `4`, the last zero of a simple random walk is at time `0`, `2` or `4` with probabilities
`3 / 8`, `1 / 4` and `3 / 8`, and never at an odd time; the time spent positive has the same law.
Up to time `14`, the last zero is at most `7` with probability exactly `1 / 2`: the even times
`0, 2, 4, 6` carry the masses `429, 231, 189, 175` (out of `2048`) of the law `u₂ₖ u₁₄₋₂ₖ`, which
add up to `1024`. By the symmetry of the law about `7`, the times `8, …, 14` carry the other half.

In the limit, the last zero of a simple random walk falls in the first half of the time interval
with probability `1 / 2`, but already in the first quarter with probability `1 / 3`, more than the
`1 / 4` a uniform law would give. The time spent positive has the same limits.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, Lemma 4.9.4 and Theorems
  4.9.5 and 4.9.6.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The last zero up to time `4` is at time `0`, `2` or `4` with probabilities `3 / 8`, `1 / 4` and
`3 / 8`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | lastZero ξ 4 ω = 0} = 3 / 8 ∧ P {ω | lastZero ξ 4 ω = 2} = 1 / 4 ∧
      P {ω | lastZero ξ 4 ω = 4} = 3 / 8 := by
  refine ⟨(h.measure_lastZero_eq_centralBinom (n := 2) (k := 0) (by norm_num)).trans ?_,
    (h.measure_lastZero_eq_centralBinom (n := 2) (k := 1) (by norm_num)).trans ?_,
    (h.measure_lastZero_eq_centralBinom (n := 2) (k := 2) (by norm_num)).trans ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]

/-- The time spent positive up to time `4` is `0`, `2` or `4` with probabilities `3 / 8`, `1 / 4`
and `3 / 8`, the law of the last zero. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | timePositive ξ 4 ω = 0} = 3 / 8 ∧ P {ω | timePositive ξ 4 ω = 2} = 1 / 4 ∧
      P {ω | timePositive ξ 4 ω = 4} = 3 / 8 := by
  refine ⟨(h.measure_timePositive_eq_centralBinom (n := 2) (k := 0) (by norm_num)).trans ?_,
    (h.measure_timePositive_eq_centralBinom (n := 2) (k := 1) (by norm_num)).trans ?_,
    (h.measure_timePositive_eq_centralBinom (n := 2) (k := 2) (by norm_num)).trans ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, Nat.centralBinom_eq_two_mul_choose,
      Nat.choose]

/-- Neither the last zero nor the time spent positive up to time `4` is odd. -/
example (h : IsSimpleRandomWalk P ξ) (j : ℕ) :
    P {ω | lastZero ξ 4 ω = 2 * j + 1} = 0 ∧ P {ω | timePositive ξ 4 ω = 2 * j + 1} = 0 :=
  ⟨measure_mono_null (fun ω hω ↦ by simp_all) (ae_iff.1 (h.ae_even_lastZero 4)),
    measure_mono_null (fun ω hω ↦ by simp_all) (ae_iff.1 (h.ae_even_timePositive 2))⟩

/-- The last zero up to time `14` is at most `7` with probability exactly `1 / 2`. -/
example (h : IsSimpleRandomWalk P ξ) : P {ω | lastZero ξ 14 ω ≤ 7} = 1 / 2 := by
  -- Split the event according to the value of the last zero, through its law on `ℕ`.
  have hL : HasLaw (lastZero ξ 14) _ P := h.hasLaw_lastZero 7
  have hsum : P {ω | lastZero ξ 14 ω ≤ 7} = ∑ m ∈ range 8, P {ω | lastZero ξ 14 ω = m} := by
    rw [sum_congr rfl fun m _ ↦ hL.measure_eq (p := (· = m)) .of_discrete,
      hL.measure_eq (p := (· ≤ 7)) .of_discrete]
    simp only [Set.ofPred_eq_eq_singleton, sum_measure_singleton]
    congr 1
    ext m
    simp [Nat.lt_succ_iff]
  -- The odd times carry no mass, and the even times carry `u₂ₖ u₁₄₋₂ₖ`.
  have hodd (j : ℕ) : P {ω | lastZero ξ 14 ω = 2 * j + 1} = 0 :=
    measure_mono_null (fun ω hω ↦ by simp_all) (ae_iff.1 (h.ae_even_lastZero 14))
  have heven (k : ℕ) (hk : k ≤ 7) : P {ω | lastZero ξ 14 ω = 2 * k} =
      k.centralBinom / 4 ^ k * ((7 - k).centralBinom / 4 ^ (7 - k)) :=
    h.measure_lastZero_eq_centralBinom hk
  have c : Nat.centralBinom 1 = 2 ∧ Nat.centralBinom 2 = 6 ∧ Nat.centralBinom 3 = 20 ∧
      Nat.centralBinom 4 = 70 ∧ Nat.centralBinom 5 = 252 ∧ Nat.centralBinom 6 = 924 ∧
      Nat.centralBinom 7 = 3432 := by decide
  have e0 : P {ω | lastZero ξ 14 ω = 0} = 3432 / 4 ^ 7 := by simpa [c] using heven 0 (by norm_num)
  have e1 : P {ω | lastZero ξ 14 ω = 2} = 2 / 4 * (924 / 4 ^ 6) := by
    simpa [c] using heven 1 (by norm_num)
  have e2 : P {ω | lastZero ξ 14 ω = 4} = 6 / 4 ^ 2 * (252 / 4 ^ 5) := by
    simpa [c] using heven 2 (by norm_num)
  have e3 : P {ω | lastZero ξ 14 ω = 6} = 20 / 4 ^ 3 * (70 / 4 ^ 4) := by
    simpa [c] using heven 3 (by norm_num)
  have o0 : P {ω | lastZero ξ 14 ω = 1} = 0 := hodd 0
  have o1 : P {ω | lastZero ξ 14 ω = 3} = 0 := hodd 1
  have o2 : P {ω | lastZero ξ 14 ω = 5} = 0 := hodd 2
  have o3 : P {ω | lastZero ξ 14 ω = 7} = 0 := hodd 3
  simp only [hsum, sum_range_succ, sum_range_zero, e0, e1, e2, e3, o0, o1, o2, o3, zero_add,
    add_zero]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- The value `1 / 2` also follows without computing any mass, from the symmetry of the discrete
arcsine law about `7`. -/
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
    have hmap : μ.map (fun k ↦ 7 - k) = μ := map_sub_betaBinomialMeasure 7 (1 / 2) (1 / 2)
    refine (Measure.measure_preimage_of_map_eq_self hmap Measurable.of_discrete.aemeasurable
      MeasurableSet.of_discrete.nullMeasurableSet).symm.trans ?_
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi]
    omega
  have htwo : 2 * μ (Set.Iic 3) = 1 := by
    have htot := prob_add_prob_compl (μ := μ) (s := Set.Iic 3) MeasurableSet.of_discrete
    rw [Set.compl_Iic, ← hsymm, ← two_mul] at htot
    exact htot
  rw [hlaw]
  exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 htwo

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
