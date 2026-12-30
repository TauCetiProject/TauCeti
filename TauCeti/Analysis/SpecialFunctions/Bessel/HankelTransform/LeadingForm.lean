/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.JY
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The leading form of the symmetric Hankel kernel

For large `x` the kernel `x^{1/2} J_ν(x)` of the Hankel transform in its symmetric form is
`(2/π)^{1/2} cos(x − νπ/2 − π/4) + O(1/x)`, the leading term of Hankel's expansion. For complex `ν`
with `Re ν ≥ −3/2` the error is at most a constant times `1/x` on all of `(0, ∞)`: near `0` the
kernel is of the order `x^{Re ν + 1/2}`.

## Main result

* `TauCeti.exists_norm_sqrt_mul_besselJ_sub_cos_le`: the bound of the error on `(0, ∞)`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.7.8, <https://dlmf.nist.gov/10.7>.
-/

public section

noncomputable section

open Asymptotics Complex Filter Set
open scoped Real

namespace TauCeti

/-- **The leading form of the kernel, uniformly on `(0, ∞)`**: for complex `ν` with `Re ν ≥ −3/2`,
the difference between `x^{1/2} J_ν(x)` and `(2/π)^{1/2} cos(x − νπ/2 − π/4)` is bounded by a
constant times `1/x` for all `x > 0`, not only for large `x`. -/
theorem exists_norm_sqrt_mul_besselJ_sub_cos_le {ν : ℂ} (hν : -3 / 2 ≤ ν.re) :
    ∃ D : ℝ, ∀ x : ℝ, 0 < x →
      ‖(√x : ℂ) * besselJ ν x - √(2 / π) * cos (x - ν * π / 2 - π / 4)‖ ≤ D / x := by
  -- Beyond `X` this is the asymptotic form of `J_ν`; on `(0, X)` both terms are `O(1/x)`.
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal_sub_cos ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  obtain ⟨M, hM0, hM⟩ := exists_norm_besselJ_le_mul_rpow ν X
  refine ⟨max C (M * X ^ (ν.re + 3 / 2) + √(2 / π) * Real.cosh (ν * π / 2).im * X),
    fun x hx ↦ (le_div_iff₀ hx).2 ?_⟩
  rcases le_or_gt X x with hxX | hxX
  · refine le_max_of_le_left ?_
    have h := hX x hxX
    rw [two_div_pi_mul_ofReal_cpow_one_half hx.le, ← div_div, Real.sqrt_div' _ hx.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    have hs : (√x : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
    have he : (√x : ℂ) * besselJ ν x - √(2 / π) * cos (x - ν * π / 2 - π / 4) =
        √x * (besselJ ν x - (√(2 / π) / √x : ℝ) * cos (x - ν * π / 2 - π / 4)) := by
      push_cast
      field_simp
    rw [he, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
    calc √x * ‖besselJ ν x - (√(2 / π) / √x : ℝ) * cos (x - ν * π / 2 - π / 4)‖ * x
        ≤ √x * (C * x ^ (-(3 / 2) : ℝ)) * x := by gcongr
      _ = C * (x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2) : ℝ) * x ^ (1 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
          ring
      _ = C := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          norm_num
  · refine le_max_of_le_right ?_
    have hcos : ‖cos (x - ν * π / 2 - π / 4)‖ ≤ Real.cosh (ν * π / 2).im := by
      have him : ((x : ℂ) - ν * π / 2 - π / 4).im = -(ν * π / 2).im := by
        rw [sub_im, sub_im, ofReal_im, show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl,
          ofReal_im]
        ring
      simpa only [him, Real.cosh_neg] using norm_cos_le_cosh_im (x - ν * π / 2 - π / 4)
    have hp : 0 ≤ ν.re + 3 / 2 := by linarith
    calc ‖(√x : ℂ) * besselJ ν x - √(2 / π) * cos (x - ν * π / 2 - π / 4)‖ * x
        ≤ (√x * (M * x ^ ν.re) + √(2 / π) * Real.cosh (ν * π / 2).im) * x := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] <;> gcongr
          exact hM x hx hxX.le
      _ = M * x ^ (ν.re + 3 / 2) + √(2 / π) * Real.cosh (ν * π / 2).im * x := by
          rw [show ν.re + 3 / 2 = 1 / 2 + ν.re + 1 by ring, Real.rpow_add_one hx.ne',
            Real.rpow_add hx, Real.sqrt_eq_rpow x]
          ring
      _ ≤ _ := by gcongr

end TauCeti
