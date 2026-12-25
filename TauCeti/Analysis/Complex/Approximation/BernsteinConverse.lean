/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bernstein's converse: geometric polynomial approximation gives analyticity

If a function `f : ℝ → ℂ` has polynomial approximations `q n` of degree at most `n` with
`‖f x - q n x‖ ≤ C ρ⁻ⁿ` on `[-1, 1]`, then `f` extends analytically to the open Bernstein ellipse
`bernsteinEllipse ρ` (`TauCeti.exists_analyticOnNhd_of_geometric_polyApprox`). For `ρ = 1` the
ellipse is empty and the statement is void.

The extension is the telescoping series `q 0 + ∑ₙ (q (n + 1) - q n)`. The difference
`q (n + 1) - q n` has degree at most `n + 1` and is bounded by `2 C ρ⁻ⁿ` on `[-1, 1]`, so by
Bernstein's lemma (`TauCeti.norm_eval_le_of_mem_bernsteinEllipse`) it is bounded by
`2 C s (s / ρ)ⁿ` on the ellipse of parameter `s`. For `1 ≤ s < ρ` these bounds are summable, so
the series converges uniformly on each smaller ellipse, and its sum is holomorphic there
(`Complex.differentiableOn_tsum_of_summable_norm`). Every point of the ellipse of parameter `ρ`
lies in a smaller one (`TauCeti.exists_lt_mem_bernsteinEllipse`). On `[-1, 1]` the partial sums
are the approximations `q n`, which converge to `f`.

## Main results

* `TauCeti.exists_analyticOnNhd_of_geometric_polyApprox`: **Bernstein's converse**.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, extended ed., SIAM, 2019,
  Theorem 8.3.
-/

public section

namespace TauCeti

open Polynomial Set Filter Topology

variable {f : ℝ → ℂ} {ρ C : ℝ} {q : ℕ → ℂ[X]}

/-- Under geometric approximation with ratio `ρ ≥ 1`, the difference of consecutive approximations
is bounded by `2 C s (s / ρ)ⁿ` on the Bernstein ellipse of parameter `s ≥ 1`. -/
private theorem norm_eval_succ_sub_eval_le (hρ : 1 ≤ ρ) (hdeg : ∀ n, (q n).natDegree ≤ n)
    (happrox : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - (q n).eval (x : ℂ)‖ ≤ C / ρ ^ n) {s : ℝ}
    (hs : 1 ≤ s) {z : ℂ} (hz : z ∈ bernsteinEllipse s) (n : ℕ) :
    ‖(q (n + 1)).eval z - (q n).eval z‖ ≤ 2 * C * s * (s / ρ) ^ n := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hC : 0 ≤ C := by
    simpa only [pow_zero, div_one] using (norm_nonneg _).trans (happrox 0 0 (by norm_num))
  have hdeg' : (q (n + 1) - q n).natDegree ≤ n + 1 :=
    (natDegree_sub_le _ _).trans (max_le (hdeg _) ((hdeg n).trans n.le_succ))
  -- On `[-1, 1]` the difference is at most `C ρ⁻⁽ⁿ⁺¹⁾ + C ρ⁻ⁿ ≤ 2 C ρ⁻ⁿ`.
  have hM (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      ‖(q (n + 1) - q n).eval (x : ℂ)‖ ≤ 2 * C / ρ ^ n := by
    have hle : C / ρ ^ (n + 1) ≤ C / ρ ^ n :=
      div_le_div_of_nonneg_left hC (pow_pos hρ₀ n) (pow_le_pow_right₀ hρ n.le_succ)
    rw [eval_sub, ← sub_sub_sub_cancel_left _ _ (f x)]
    calc ‖f x - (q n).eval (x : ℂ) - (f x - (q (n + 1)).eval (x : ℂ))‖
        ≤ ‖f x - (q n).eval (x : ℂ)‖ + ‖f x - (q (n + 1)).eval (x : ℂ)‖ := norm_sub_le _ _
      _ ≤ C / ρ ^ n + C / ρ ^ n := add_le_add (happrox n x hx) ((happrox (n + 1) x hx).trans hle)
      _ = 2 * C / ρ ^ n := by ring
  have h := norm_eval_le_of_mem_bernsteinEllipse hs hdeg' hM hz
  rw [eval_sub] at h
  refine h.trans_eq ?_
  rw [div_pow, pow_succ]
  field_simp

/-- **Bernstein's converse.** If polynomials `q n` of degree at most `n` approximate
`f : ℝ → ℂ` on `[-1, 1]` with error at most `C / ρ ^ n`, `ρ ≥ 1`, then `f` extends to a function
analytic on the open Bernstein ellipse `bernsteinEllipse ρ`. For `ρ = 1` the ellipse is empty. -/
theorem exists_analyticOnNhd_of_geometric_polyApprox (hρ : 1 ≤ ρ) (q : ℕ → ℂ[X])
    (hdeg : ∀ n, (q n).natDegree ≤ n)
    (happrox : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - (q n).eval (x : ℂ)‖ ≤ C / ρ ^ n) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (bernsteinEllipse ρ) ∧ ∀ x ∈ Icc (-1 : ℝ) 1, F x = f x := by
  rcases hρ.eq_or_lt with rfl | hρ1
  · exact ⟨fun z ↦ f z.re, by simp, fun x _ ↦ by simp⟩
  set F : ℂ → ℂ := fun z ↦ (q 0).eval z + ∑' n, ((q (n + 1)).eval z - (q n).eval z)
  -- On the ellipse of parameter `s < ρ` the terms are bounded by a summable geometric sequence.
  have hsum {s : ℝ} (hs : 1 ≤ s) (hsρ : s < ρ) :
      Summable fun n : ℕ ↦ 2 * C * s * (s / ρ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 hsρ)).mul_left _
  have hdiff {s : ℝ} (hs : 1 ≤ s) (hsρ : s < ρ) : DifferentiableOn ℂ F (bernsteinEllipse s) :=
    (q 0).differentiable.differentiableOn.add (Complex.differentiableOn_tsum_of_summable_norm
      (hsum hs hsρ) (fun n ↦ ((q (n + 1)).differentiable.sub (q n).differentiable).differentiableOn)
      (isOpen_bernsteinEllipse s) fun n _ hw ↦ norm_eval_succ_sub_eval_le hρ hdeg happrox hs hw n)
  refine ⟨F, (DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_bernsteinEllipse ρ)),
    fun x hx ↦ ?_⟩
  · obtain ⟨s, hs1, hsρ, hzs⟩ := exists_lt_mem_bernsteinEllipse hρ hz
    exact ((hdiff hs1.le hsρ).differentiableAt
      ((isOpen_bernsteinEllipse s).mem_nhds hzs)).differentiableWithinAt
  · -- At a real point the partial sums telescope to `q N`, which tends both to `F x` and `f x`.
    obtain ⟨s, hs1, hsρ, hxs⟩ :=
      exists_lt_mem_bernsteinEllipse hρ (ofReal_mem_bernsteinEllipse_of_mem_Icc hρ1 hx)
    have hF : Tendsto (fun N ↦ (q N).eval (x : ℂ)) atTop (𝓝 (F x)) := by
      have h := ((hsum hs1.le hsρ).of_norm_bounded (norm_eval_succ_sub_eval_le hρ hdeg happrox
        hs1.le hxs)).hasSum.tendsto_sum_nat.const_add ((q 0).eval (x : ℂ))
      simpa only [Finset.sum_range_sub (fun n ↦ (q n).eval (x : ℂ)), add_sub_cancel] using h
    have hf : Tendsto (fun N ↦ (q N).eval (x : ℂ)) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hρ1))
      rw [norm_sub_rev]
      exact happrox N x hx
    exact tendsto_nhds_unique hF hf

end TauCeti
