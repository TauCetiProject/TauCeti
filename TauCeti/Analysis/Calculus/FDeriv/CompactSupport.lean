/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Taylor remainders of compactly supported functions

The first-order Taylor remainder `f (x + h) - f x - Df(x) h` of a `C²` function is quadratic in
the increment `h`, locally uniformly in the base point `x`. For a compactly supported function the
bound is uniform in `x` and even improves by the factor `1 / (1 + ‖x‖²)`: for large `x` both `f x`
and `Df(x)` vanish, and `f (x + h)` can be nonzero only if `h` is at least comparable to `x`.

This decay compensates a quadratic growth in `x` of the increments. It is what keeps the jump part
of the generator of a stochastic differential equation with Lipschitz coefficients bounded.

## Main results

* `HasCompactSupport.exists_norm_add_sub_sub_fderiv_le`: the bound
  `‖f (x + h) - f x - Df(x) h‖ ≤ C ‖h‖² / (1 + ‖x‖²)` for `f` of class `C²` with compact support.
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- **The Taylor remainder of a compactly supported function.** If `f` is of class `C²` with
compact support, then for some constant `C`, all points `x` and all increments `h`,
`‖f (x + h) - f x - Df(x) h‖ ≤ C ‖h‖² / (1 + ‖x‖²)`. -/
theorem HasCompactSupport.exists_norm_add_sub_sub_fderiv_le (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 2 f) :
    ∃ C, 0 ≤ C ∧ ∀ x h, ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ C * ‖h‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hfc.fderiv ℝ)
    (hf.fderiv_right (m := 1) one_add_one_eq_two.le) one_ne_zero
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hsupp⟩ := hfc.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨L * (1 + 4 * R ^ 2) + 8 * M + M * R⁻¹ ^ 2, by positivity, fun x h ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt ‖x‖ (2 * R) with hx | hx
  · -- Near the support the derivative is Lipschitz.
    have h1 := hL.norm_add_sub_sub_fderiv_le (hf.differentiable two_ne_zero) x h
    have h2 : ‖x‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg x]
    calc ‖f (x + h) - f x - fderiv ℝ f x h‖ * (1 + ‖x‖ ^ 2)
        ≤ (L * ‖h‖ * ‖h‖) * (1 + 4 * R ^ 2) := by gcongr
      _ = L * (1 + 4 * R ^ 2) * ‖h‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 8 * M + M * R⁻¹ ^ 2 by positivity]
  · -- Away from it only `f (x + h)` can be nonzero, and only for `‖h‖ ≥ ‖x‖ / 2`.
    have hxs : x ∉ tsupport f := fun hxs ↦ by
      have := mem_closedBall_zero_iff.1 (hsupp hxs)
      linarith
    rw [image_eq_zero_of_notMem_tsupport hxs, fderiv_of_notMem_tsupport ℝ hxs]
    by_cases hxh : f (x + h) = 0
    · simp only [hxh, sub_zero, FunLike.coe_zero, Pi.zero_apply, norm_zero, zero_mul]
      positivity
    have h1 : ‖x + h‖ ≤ R := mem_closedBall_zero_iff.1 (hsupp (subset_tsupport f hxh))
    have h2 : ‖x‖ ≤ 2 * ‖h‖ := by linarith [norm_sub_le_norm_add x h]
    have h3 : 1 ≤ R⁻¹ ^ 2 * ‖h‖ ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hR]; linarith)
    have h4 : ‖x‖ ^ 2 ≤ 8 * ‖h‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp only [sub_zero, FunLike.coe_zero, Pi.zero_apply]
    calc ‖f (x + h)‖ * (1 + ‖x‖ ^ 2) ≤ M * (R⁻¹ ^ 2 * ‖h‖ ^ 2 + 8 * ‖h‖ ^ 2) := by
          gcongr
          exact hM _
      _ = (8 * M + M * R⁻¹ ^ 2) * ‖h‖ ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ L * (1 + 4 * R ^ 2) by positivity]
