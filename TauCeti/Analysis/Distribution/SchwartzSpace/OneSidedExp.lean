/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A Schwartz function equal to the exponential on the negative half-line

The function `w ↦ exp w` decays faster than any power as `w → -∞`, so cutting it off smoothly on
the right gives a Schwartz function: `w ↦ exp w * smoothTransition (1 - w)` equals `exp w` for
`w ≤ 0` and vanishes for `w ≥ 1`. Its derivatives are `exp` left of `0`, vanish right of `1`, and
are bounded on `[-1, 1]`, and `|w| ^ k exp w ≤ k!` for `w ≤ 0`.

Composed with a logarithm, such a function reproduces the ratio `ρ = exp (log ρ)` for every
`0 < ρ ≤ 1`, and Fourier inversion then writes `ρ` as a superposition of the imaginary powers
`ρ ^ (2π i r)` with a rapidly decaying weight.

## Main statements

* `SchwartzMap.exists_eq_exp_of_nonpos`: there is a Schwartz function `ψ : 𝓢(ℝ, 𝕜)` with
  `ψ w = exp w` for every `w ≤ 0`, for `𝕜 = ℝ` or `ℂ`.
-/

public section

namespace SchwartzMap

open Real
open scoped ContDiff SchwartzMap

/-- There is a real Schwartz function agreeing with the exponential on `(-∞, 0]`. -/
private theorem exists_real_eq_exp_of_nonpos : ∃ ψ : 𝓢(ℝ, ℝ), ∀ w ≤ 0, ψ w = exp w := by
  let f : ℝ → ℝ := fun w ↦ exp w * smoothTransition (1 - w)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_exp.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hleft (w : ℝ) (hw : w ≤ 0) : f w = exp w := by
    simp [f, smoothTransition.one_of_one_le (show 1 ≤ 1 - w by linarith)]
  refine ⟨⟨f, hf, fun k n ↦ ?_⟩, hleft⟩
  have hg : Continuous fun x : ℝ ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ :=
    (continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C k.factorial, fun x ↦ ?_⟩
  rcases lt_or_ge x (-1) with hx | hx
  · -- Left of `-1` the function is `exp`, and `|x| ^ k exp x ≤ k!`.
    have heq : f =ᶠ[nhds x] exp := by
      filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with w hw
      exact hleft w (Set.mem_Iio.1 hw).le
    rw [heq.iteratedFDeriv ℝ n |>.eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_exp, norm_eq_abs, norm_eq_abs,
      abs_of_pos (exp_pos x), abs_of_neg (by linarith)]
    refine le_max_of_le_right ?_
    have h := pow_div_factorial_le_exp (x := -x) (by linarith) k
    rw [div_le_iff₀ (by positivity)] at h
    calc (-x) ^ k * exp x ≤ exp (-x) * k.factorial * exp x := by gcongr
      _ = k.factorial := by rw [mul_right_comm, ← exp_add]; simp
  rcases le_or_gt x 1 with hx' | hx'
  · exact le_max_of_le_left (by simpa using hC x ⟨hx, hx'⟩)
  · -- Right of `1` the function vanishes.
    have heq : f =ᶠ[nhds x] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds hx'] with w hw
      simp [f, smoothTransition.zero_of_nonpos (show 1 - w ≤ 0 by linarith [Set.mem_Ioi.1 hw])]
    rw [heq.iteratedFDeriv ℝ n |>.eq_of_nhds, iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    positivity

/-- There is a Schwartz function `ψ : 𝓢(ℝ, 𝕜)` with `ψ w = exp w` for every `w ≤ 0`. Its Fourier
inversion formula writes every `0 < ρ ≤ 1` as `ψ (log ρ)`, a superposition of the imaginary powers
`ρ ^ (2π i r)` with a rapidly decaying weight. -/
theorem exists_eq_exp_of_nonpos (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ψ : 𝓢(ℝ, 𝕜), ∀ w ≤ 0, ψ w = exp w := by
  obtain ⟨ψ, hψ⟩ := exists_real_eq_exp_of_nonpos
  exact ⟨postcompCLM (RCLike.ofRealCLM (K := 𝕜)) ψ, fun w hw ↦ by
    simp [postcompCLM_apply, hψ w hw]⟩

end SchwartzMap
