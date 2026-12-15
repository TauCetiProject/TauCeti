/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The sequence `(1 - 1/n)ⁿ`

The sequence `(1 - 1/n)ⁿ` increases in `n ≥ 1` (`TauCeti.monotoneOn_one_sub_one_div_pow`) and
tends to `e⁻¹` by `Real.tendsto_one_add_div_pow_exp`.
Mathlib's `Real.one_sub_div_pow_le_exp_neg`
bounds it by `e⁻¹`. The monotonicity step `(1 - 1/n)ⁿ ≤ (1 - 1/(n+1))ⁿ⁺¹`
follows from Bernoulli's inequality in the form `pow_add_mul_le_add_pow`.
-/

public section

open Filter Topology

namespace TauCeti

/-- For `n ≥ 1`, `(1 - 1/n)ⁿ ≤ (1 - 1/(n + 1))ⁿ⁺¹`. -/
theorem one_sub_one_div_pow_le_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  set x := 1 - 1 / (n : ℝ)
  set y := 1 - 1 / ((n + 1 : ℕ) : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn')
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
  have h : x + ↑(n + 1) * (y - x) = 1 := by
    simp only [x, y, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hB := pow_add_mul_le_add_pow (b := y - x) hx (by linarith) (n + 1)
  calc
    x ^ n = x ^ n * (x + ↑(n + 1) * (y - x)) := by rw [h, mul_one]
    _ = x ^ (n + 1) + ↑(n + 1) * x ^ n * (y - x) := by ring
    _ ≤ y ^ (n + 1) := by simpa only [Nat.add_sub_cancel, add_sub_cancel] using hB

/-- The sequence `(1 - 1/n)ⁿ` increases in `n ≥ 1`. -/
theorem monotoneOn_one_sub_one_div_pow :
    MonotoneOn (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hn ↦ one_sub_one_div_pow_le_succ hn

/-- The probability of drawing a fixed index at least once in `n` draws tends to `1 - e⁻¹`. -/
theorem tendsto_one_sub_one_sub_one_div_pow :
    Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-1))) := by
  refine tendsto_const_nhds.sub ?_
  exact (Real.tendsto_one_add_div_pow_exp (-1)).congr fun _ ↦ by rw [neg_div, ← sub_eq_add_neg]

end TauCeti
