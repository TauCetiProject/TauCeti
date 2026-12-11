/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Laws

/-!
# Examples of laws of arithmetic observations

* The constant observation `7` on `{1, 2, 3, 4}` has mass `1` at `7`, not `1 / 4`.
* On `{1, 2}` the identity observation has cumulative distribution function `1 / 2` at `1`:
  the sample starts at `1`, not at `0`, and the endpoint is inclusive.
* The constant observation `1` has characteristic function `i` at `π / 2`, with the phase
  `exp (i t x)` and no factor `2 π`.
* With the scale `s_m = m + 1`, the normalized `ω` and `Ω` observations converge in distribution
  together, whatever the centers.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

example : ((empiricalMeasure (· + 1) 3 : Measure ℕ).map fun _ => (7 : ℝ)).real {7} = 1 := by
  rw [empiricalMeasure_add_one_map_real_apply 3 _ (measurableSet_singleton 7)]
  norm_num

example :
    cdf ((empiricalMeasure (· + 1) 1 : Measure ℕ).map fun n : ℕ => (n : ℝ)) 1 = 1 / 2 := by
  rw [cdf_empiricalMeasure_add_one_map]
  have : #{k ∈ range (1 + 1) | ((k + 1 : ℕ) : ℝ) ≤ 1} = 1 := by
    rw [show {k ∈ range (1 + 1) | ((k + 1 : ℕ) : ℝ) ≤ 1} = {0} by ext k; simp, card_singleton]
  rw [this]
  norm_num

example (m : ℕ) :
    charFun ((empiricalMeasure (· + 1) m : Measure ℕ).map fun _ => (1 : ℝ)) (Real.pi / 2) =
      Complex.I := by
  rw [charFun_empiricalMeasure_add_one_map]
  push_cast
  rw [mul_one, Complex.exp_pi_div_two_mul_I, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

example {γ : Type*} [MeasurableSpace γ] {ν : Measure γ} [IsProbabilityMeasure ν] {Z : γ → ℝ}
    (b : ℕ → ℝ) :
    TendstoInDistribution (fun m n => ((ω n : ℝ) - b m) / (m + 1)) atTop Z
        (fun m => (empiricalMeasure (· + 1) m : Measure ℕ)) ν ↔
      TendstoInDistribution (fun m n => ((Ω n : ℝ) - b m) / (m + 1)) atTop Z
        (fun m => (empiricalMeasure (· + 1) m : Measure ℕ)) ν :=
  tendstoInDistribution_cardDistinctFactors_sub_div_iff b
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
