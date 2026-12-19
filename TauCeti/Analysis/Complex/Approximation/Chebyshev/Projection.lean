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
import TauCeti.Algebra.Order.Field.Basic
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

/-- **Absolute summability of Chebyshev coefficients.** The Chebyshev coefficients on `[-1, 1]` of
a function complex differentiable on a Bernstein ellipse of parameter `ρ > 1` are absolutely
summable. -/
theorem summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    Summable fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ := by
  -- `f` is bounded on the compact closed ellipse `K` of a parameter `σ ∈ (1, ρ)`.
  obtain ⟨σ, hσ, hσρ'⟩ := exists_between hρ
  have hσρ : σ + σ⁻¹ < ρ + ρ⁻¹ := strictMonoOn_add_inv hσ.le hρ.le hσρ'
  set K : Set ℂ := {z | ‖z - 1‖ + ‖z + 1‖ ≤ σ + σ⁻¹}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := σ + σ⁻¹)).subset fun z hz ↦ ?_)
    have h2 : ‖(2 : ℂ) * z‖ ≤ ‖z - 1‖ + ‖z + 1‖ := by
      rw [show (2 : ℂ) * z = (z - 1) + (z + 1) by ring]
      exact norm_add_le _ _
    rw [norm_mul, Complex.norm_two] at h2
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖z - 1‖ + ‖z + 1‖ ≤ σ + σ⁻¹ from hz, norm_nonneg z]
  have hKρ : K ⊆ bernsteinEllipse ρ := fun z hz ↦
    mem_bernsteinEllipse_iff.2 ((Set.mem_ofPred_eq ▸ hz).trans_lt hσρ)
  have hσK : bernsteinEllipse σ ⊆ K := fun z hz ↦
    Set.mem_ofPred_eq ▸ (mem_bernsteinEllipse_iff.1 hz).le
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKρ)
  refine (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hasSum_div_pow_add_one hσ (2 * C) 0).summable)
  simpa using norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hσ
    (hf.mono (hσK.trans hKρ)) (fun z hz ↦ hC z (hσK hz)) (k + (0 + 1))

/-- For a function differentiable and bounded by `M` on a Bernstein ellipse of parameter `ρ > 1`,
the sum of the norms of the Chebyshev coefficients of degrees above `n` is at most
`2 M / (ρⁿ (ρ - 1))`. -/
private theorem tsum_norm_chebyshevCoeff_add_le (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (n : ℕ) :
    ∑' k, ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (n + 1))‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  have hle (k : ℕ) :
      ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (n + 1))‖ ≤ 2 * M / ρ ^ (k + (n + 1)) := by
    simpa using norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hρ hf hM (k + (n + 1))
  have h := hasSum_div_pow_add_one hρ (2 * M) n
  exact (((summable_nat_add_iff (n + 1)).2
    (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf)).tsum_le_tsum
      hle h.summable).trans_eq h.tsum_eq

/-- **Geometric convergence of Chebyshev projections** (Trefethen, Theorem 8.2). If `f` is complex
differentiable on `bernsteinEllipse ρ`, `ρ > 1`, and bounded there by `M`, then its Chebyshev
projection `f_n` satisfies `‖f - f_n‖ ≤ 2 M / (ρⁿ (ρ - 1))` on `[-1, 1]`, for every `n`. -/
theorem norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevProj (fun y : ℝ ↦ f y) n x‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  exact (norm_sub_chebyshevProj_le_tsum (continuousOn_ofReal_of_differentiableOn hρ hf)
    (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf) n hx).trans
      (tsum_norm_chebyshevCoeff_add_le hρ hf hM n)

/-- The case of a complete space of
`TauCeti.norm_sub_chebyshevInterp_le_of_differentiableOn_bernsteinEllipse`. -/
private theorem norm_sub_chebyshevInterp_le_of_completeSpace [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp (fun y : ℝ ↦ f y) n x‖ ≤ 4 * M / (ρ ^ n * (ρ - 1)) := by
  refine (norm_sub_chebyshevInterp_le_tsum (continuousOn_ofReal_of_differentiableOn hρ hf)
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
  have hmap := map_chebyshevInterp (ι.restrictScalars ℝ : E →ₗ[ℝ] UniformSpace.Completion E)
    (fun y : ℝ ↦ f y) n x
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars'] at hmap
  rwa [← hmap, ← map_sub, hι] at h

end TauCeti
