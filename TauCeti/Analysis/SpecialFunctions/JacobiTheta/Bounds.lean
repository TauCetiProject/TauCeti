/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Summable shifted Gaussian bounds

The shifted Gaussian bound `exp(−π(c (k + a)² − 2S|k + a|))` is summable over the integers
for `c > 0` and every real `S`. These bounds control theta series with real characteristics
uniformly on slabs in the imaginary coordinates.

Completing the square on each sign of `k + a` bounds the term by a constant times the sum of two
Gaussians, centred at `−a ± S / c`, whose lattice sums converge.

The statement is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0),
`DLMF/RiemannTheta/Basic/Convergence.lean`.
-/

public section

open scoped Real

namespace TauCeti

/-- The shifted Gaussian `k ↦ exp(−π(c (k + a)² − 2S|k + a|))` is summable over `ℤ` for every
`c > 0` and every real `S`. -/
theorem summable_exp_neg_mul_sq_sub_mul_abs {c : ℝ} (hc : 0 < c) (S a : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) := by
  have hb : 0 < (π * c)⁻¹ := inv_pos.2 (mul_pos Real.pi_pos hc)
  have hsum (t : ℝ) : Summable fun k : ℤ ↦ Real.exp (-((k : ℝ) - t) ^ 2 / (π * c)⁻¹) := by
    simpa using Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 t hb
  refine (((hsum (-a + S / c)).add (hsum (-a + -S / c))).mul_left
    (Real.exp (π * S ^ 2 / c))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  -- Completing the square: `s` is `S` or `-S`, according to the sign of `k + a`.
  have hsq (s : ℝ) (hs : S * |(k : ℝ) + a| = s * (k + a)) (hs2 : s ^ 2 = S ^ 2) :
      Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) =
        Real.exp (π * S ^ 2 / c) * Real.exp (-((k : ℝ) - (-a + s / c)) ^ 2 / (π * c)⁻¹) := by
    rw [← Real.exp_add, mul_assoc 2, hs, ← hs2]
    congr 1
    field_simp
    ring
  rcases le_total 0 ((k : ℝ) + a) with h | h
  · rw [hsq S (by rw [abs_of_nonneg h]) rfl]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [hsq (-S) (by rw [abs_of_nonpos h, mul_neg, neg_mul]) (neg_sq S)]
    gcongr
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end TauCeti
