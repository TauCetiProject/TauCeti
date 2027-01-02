/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The function `log (z + √(1 + z²))`

With the principal square root and the principal logarithm, `z ↦ log (z + √(1 + z ^ 2))` is the
principal inverse hyperbolic sine (DLMF 4.37.16). This file proves, for `1 + z ^ 2` in the slit
plane (that is, for `z` off the two rays `i [1, ∞)` and `-i [1, ∞)`), that `z + √(1 + z ^ 2)` has
positive real part and that the function has derivative `(√(1 + z ^ 2))⁻¹`.

## Main results

* `Complex.add_sqrt_one_add_sq_re_pos`: `0 < re (z + √(1 + z ^ 2))`.
* `Complex.mul_ofReal_add_sqrt_one_add_sq_re_pos`: `0 < re (z t + √(1 + z ^ 2))` for `|t| ≤ 1`.
* `Complex.hasDerivAt_log_add_sqrt_one_add_sq`: the derivative of `log (z + √(1 + z ^ 2))` is
  `(√(1 + z ^ 2))⁻¹`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 4.37.16 and 4.38.9.

The positivity argument follows `sqrt_one_add_sq_data` in B. Braams, `lean-DLMF`, file
`DLMF/Hypergeometric/Elementary/ElementaryValueTools.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

namespace Complex

/-- If `1 + z ^ 2` is in the slit plane, then `z + √(1 + z ^ 2)` has positive real part. -/
theorem add_sqrt_one_add_sq_re_pos {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    0 < (z + sqrt (1 + z ^ 2)).re := by
  have hs : 0 < (sqrt (1 + z ^ 2)).re := (sqrt_re_pos_iff _).2 hz
  -- `u = √(1 + z²) + z` and `√(1 + z²) - z` are inverse to each other
  have hmul : (z + sqrt (1 + z ^ 2)) * (sqrt (1 + z ^ 2) - z) = 1 := by
    linear_combination sq_sqrt (1 + z ^ 2)
  have hinv : sqrt (1 + z ^ 2) - z = (z + sqrt (1 + z ^ 2))⁻¹ := eq_inv_of_mul_eq_one_right hmul
  -- so their real parts have the same sign, and they add up to `2 re √(1 + z²) > 0`
  have hre : (sqrt (1 + z ^ 2) - z).re =
      (z + sqrt (1 + z ^ 2)).re / normSq (z + sqrt (1 + z ^ 2)) := by rw [hinv, inv_re]
  by_contra! h
  have h' : (sqrt (1 + z ^ 2) - z).re ≤ 0 :=
    hre ▸ div_nonpos_of_nonpos_of_nonneg h (normSq_nonneg _)
  rw [add_re] at h
  rw [sub_re] at h'
  linarith

/-- If `1 + z ^ 2` is in the slit plane, then `z t + √(1 + z ^ 2)` has positive real part for
every real `t ∈ [-1, 1]`. -/
theorem mul_ofReal_add_sqrt_one_add_sq_re_pos {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) {t : ℝ}
    (ht : |t| ≤ 1) : 0 < (z * t + sqrt (1 + z ^ 2)).re := by
  have hp := add_sqrt_one_add_sq_re_pos hz
  have hm := add_sqrt_one_add_sq_re_pos (z := -z) (by rwa [neg_sq])
  rw [neg_sq, add_re, neg_re] at hm
  rw [add_re] at hp
  rw [add_re, re_mul_ofReal]
  have h : |z.re * t| ≤ |z.re| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h' : |z.re| < (sqrt (1 + z ^ 2)).re := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith [neg_abs_le (z.re * t)]

/-- If `1 + z ^ 2` is in the slit plane, then `log (z + √(1 + z ^ 2))`, the principal inverse
hyperbolic sine, has derivative `(√(1 + z ^ 2))⁻¹` at `z`. -/
theorem hasDerivAt_log_add_sqrt_one_add_sq {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (w + sqrt (1 + w ^ 2))) (sqrt (1 + z ^ 2))⁻¹ z := by
  have hpos := add_sqrt_one_add_sq_re_pos hz
  have hs0 : sqrt (1 + z ^ 2) ≠ 0 := sqrt_eq_zero_iff.not.2 (slitPlane_ne_zero hz)
  have hu0 : z + sqrt (1 + z ^ 2) ≠ 0 := fun h => by simp [h] at hpos
  have hsq : HasDerivAt (fun w : ℂ => 1 + w ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have hsqrt := (hasDerivAt_sqrt hz).comp z hsq
  -- the sum of the identity and the composition `sqrt ∘ _` unfolds to the function below
  have hadd : HasDerivAt (fun w : ℂ => w + sqrt (1 + w ^ 2))
      (1 + (1 + z ^ 2) ^ (-1 / 2 : ℂ) / 2 * (2 * z)) z := (hasDerivAt_id' z).add hsqrt
  refine (hadd.clog (mem_slitPlane_iff.2 (Or.inl hpos))).congr_deriv ?_
  -- `(1 + z²) ^ (-1 / 2) = (√(1 + z²))⁻¹`
  rw [show (-1 / 2 : ℂ) = -2⁻¹ by norm_num, cpow_neg, ← sqrt]
  field_simp
  ring

end Complex
