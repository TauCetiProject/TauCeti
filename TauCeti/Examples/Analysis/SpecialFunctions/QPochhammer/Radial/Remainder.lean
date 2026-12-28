/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Remainder
import TauCeti.NumberTheory.Bernoulli.Polynomials

/-!
# The first coefficient of the radial remainder

For `m = 1` the coefficient of `ε` in the radial remainder of the q-Pochhammer product is
`-(ν / 2 + 1 / 12) w / (1 - w)`. So at `w = 1 / 2` and `ν = 0` the remainder is
`-ε / 12 + O(ε ^ 2)`.
The last example shows that the condition on the shift in
`TauCeti.exists_norm_pochhammerRadialPsi_sub_sum_le_of_norm_le` excludes products with a vanishing
factor.
-/

open TauCeti TauCeti.Polylog

example (w ν : ℂ) :
    (pochhammerRadialCoeff 1 1 w 2).eval ν = -(ν / 2 + 1 / 12) * (w / (1 - w)) := by
  simp [eval_pochhammerRadialCoeff, Polynomial.bernoulli_two]
  ring

example : ∃ C, ∀ ε > (0 : ℝ), ‖pochhammerRadialPsi 1 1 (1 / 2) 0 ε + ε / 12‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_norm_pochhammerRadialPsi_sub_sum_le_of_norm_le one_ne_zero
    (show (1 / 2 : ℝ) < 1 by norm_num) one_le_two
  refine ⟨C, fun ε hε ↦ ?_⟩
  have h := hC 1 .one ε hε (1 / 2) 0 (by norm_num)
    (by simpa using div_nonneg (Real.log_nonneg one_le_two) zero_le_two)
  have hcoeff : (pochhammerRadialCoeff 1 1 (1 / 2) 2).eval 0 = -1 / 12 := by
    norm_num [eval_pochhammerRadialCoeff, Polynomial.bernoulli_two]
  simp only [Finset.Icc_self, Finset.sum_singleton, hcoeff, norm_zero, add_zero, one_pow,
    mul_one] at h
  convert h using 2
  ring

-- For `m = 1`, `w = exp (-ε)` and `ν = -2` the first factor of `(q w exp (-ν ε); q)_∞` vanishes,
-- and the condition `-Re ν ε / m ≤ -Log ρ / 2` fails for `ρ = ‖w‖`.
example {ε : ℝ} (hε : 0 < ε) :
    1 - Real.exp (-ε) * Real.exp (-ε) * Real.exp (-(-2 * ε)) = 0 ∧
      ¬ -(-2 * ε / 1) ≤ -Real.log (Real.exp (-ε)) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  · rw [Real.log_exp]
    linarith
