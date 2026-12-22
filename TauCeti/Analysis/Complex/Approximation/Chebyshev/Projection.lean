/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Coeff
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Geometric convergence of Chebyshev projections and interpolants

Let `f` be complex differentiable and bounded by `M` on the Bernstein ellipse of parameter `ρ > 1`.
Its Chebyshev coefficients have norm at most `2 M ρ⁻ᵏ` for `k ≥ 1`, so its series converges
absolutely on `[-1, 1]`, and the sum of the coefficient norms for degrees above `n` is at most
`2 M / (ρⁿ (ρ - 1))`. This number bounds the error of the Chebyshev projection `f_n` on `[-1, 1]`,
and twice this number bounds the error of the interpolant `p_n` in the Chebyshev points
`cos (jπ/n)`, for every `n`, including `n = 0`, where `p₀` is the constant `f 1`.

## Main results

* `TauCeti.summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse`: the Chebyshev
  coefficients are absolutely summable (without the bound `M`).
* `TauCeti.norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse`:
  `‖f - f_n‖ ≤ 2 M / (ρⁿ (ρ - 1))` on `[-1, 1]`, for values in a complex Banach space.
* `TauCeti.norm_sub_chebyshevInterp_le_of_differentiableOn_bernsteinEllipse`:
  `‖f - p_n‖ ≤ 4 M / (ρⁿ (ρ - 1))` on `[-1, 1]`, for values in a complex normed space.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 8.2.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {ρ M : ℝ}

/-- A function complex differentiable on a Bernstein ellipse of parameter `ρ > 1` is continuous on
`[-1, 1]`. -/
private theorem continuousOn_ofReal_of_differentiableOn (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    ContinuousOn (fun x : ℝ ↦ f x) (Icc (-1) 1) :=
  hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
    fun _ hx ↦ ofReal_mem_bernsteinEllipse_of_mem_Icc hρ hx

/-- For a function differentiable and bounded by `M` on a Bernstein ellipse of parameter `ρ > 1`,
every Chebyshev coefficient has norm at most `2 M ρ⁻ᵏ`, that of degree `0` included. -/
private theorem norm_chebyshevCoeff_le_two_mul_div_pow (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (k : ℕ) : ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤ 2 * M / ρ ^ k := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (ofReal_mem_bernsteinEllipse_of_mem_Icc (x := 0) hρ (by norm_num)))
  refine (norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hρ hf hM k).trans ?_
  gcongr
  split_ifs <;> norm_num

/-- **Absolute summability of Chebyshev coefficients.** The Chebyshev coefficients on `[-1, 1]` of
a function complex differentiable on a Bernstein ellipse of parameter `ρ > 1` are absolutely
summable. -/
theorem summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    Summable fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ := by
  -- `f` is bounded on the compact closure of the ellipse of a parameter `σ ∈ (1, ρ)`.
  obtain ⟨σ, hσ, hσρ⟩ := exists_between hρ
  have hsub := closure_bernsteinEllipse_subset hσ.le hσρ
  obtain ⟨C, hC⟩ := (isCompact_closure_bernsteinEllipse σ).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  exact summable_of_le_div_pow hσ (fun _ ↦ norm_nonneg _) <|
    norm_chebyshevCoeff_le_two_mul_div_pow hσ (hf.mono (subset_closure.trans hsub))
      fun z hz ↦ hC z (subset_closure hz)

/-- For a function differentiable and bounded by `M` on a Bernstein ellipse of parameter `ρ > 1`,
the sum of the norms of the Chebyshev coefficients of degrees above `n` is at most
`2 M / (ρⁿ (ρ - 1))`. -/
private theorem tsum_norm_chebyshevCoeff_add_le (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (n : ℕ) :
    ∑' k, ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (n + 1))‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  have hρ₀ : ρ ≠ 0 := by positivity
  have : ρ - 1 ≠ 0 := (sub_pos.2 hρ).ne'
  refine (tsum_nat_add_le_of_le_div_pow hρ (fun _ ↦ norm_nonneg _)
    (norm_chebyshevCoeff_le_two_mul_div_pow hρ hf hM) (n + 1)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- **Geometric convergence of Chebyshev projections** (Trefethen, Theorem 8.2). If `f` is complex
differentiable on `bernsteinEllipse ρ`, `ρ > 1`, and bounded there by `M`, then its Chebyshev
projection `f_n` satisfies `‖f - f_n‖ ≤ 2 M / (ρⁿ (ρ - 1))` on `[-1, 1]`, for every `n`. -/
theorem norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevProj (fun y : ℝ ↦ f y) n x‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  exact ((continuousOn_ofReal_of_differentiableOn hρ hf).norm_sub_chebyshevProj_le_tsum
    (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf) n hx).trans
      (tsum_norm_chebyshevCoeff_add_le hρ hf hM n)

/-- The case of a complete space of
`TauCeti.norm_sub_chebyshevInterp_le_of_differentiableOn_bernsteinEllipse`. -/
private theorem norm_sub_chebyshevInterp_le_of_completeSpace [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp (fun y : ℝ ↦ f y) n x‖ ≤ 4 * M / (ρ ^ n * (ρ - 1)) := by
  refine ((continuousOn_ofReal_of_differentiableOn hρ hf).norm_sub_chebyshevInterp_le_two_mul_tsum
    (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf) n hx).trans
      ((mul_le_mul_of_nonneg_left (tsum_norm_chebyshevCoeff_add_le hρ hf hM n)
        zero_le_two).trans_eq ?_)
  ring

/-- **Geometric convergence of Chebyshev interpolants** (Trefethen, Theorem 8.2). If `f` is complex
differentiable on `bernsteinEllipse ρ`, `ρ > 1`, and bounded there by `M`, then its interpolant
`p_n` in the Chebyshev points `cos (jπ/n)`, `j ≤ n`, satisfies `‖f - p_n‖ ≤ 4 M / (ρⁿ (ρ - 1))` on
`[-1, 1]`, for every `n`. The space of values need not be complete. -/
theorem norm_sub_chebyshevInterp_le_of_differentiableOn_bernsteinEllipse (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp (fun y : ℝ ↦ f y) n x‖ ≤ 4 * M / (ρ ^ n * (ρ - 1)) := by
  -- Pass to the completion, an isometric embedding that commutes with interpolation.
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι (v : E) : ‖ι v‖ = ‖v‖ := UniformSpace.Completion.norm_coe v
  have h := norm_sub_chebyshevInterp_le_of_completeSpace (f := fun z ↦ ι (f z)) hρ
    (ι.differentiable.comp_differentiableOn hf) (fun z hz ↦ (hι _).trans_le (hM z hz)) n hx
  have hmap := (ι.restrictScalars ℝ : E →ₗ[ℝ] UniformSpace.Completion E).map_chebyshevInterp
    (fun y : ℝ ↦ f y) n x
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars'] at hmap
  rwa [← hmap, ← map_sub, hι] at h

end TauCeti
