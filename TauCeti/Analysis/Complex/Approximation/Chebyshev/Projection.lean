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
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Coeff
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence

/-!
# Geometric convergence of Chebyshev projections and interpolants

Let `f` be complex differentiable and bounded by `M` on the Bernstein ellipse of parameter `ρ > 1`.
Its Chebyshev coefficients are at most `2 M ρ⁻ᵏ` for `k ≥ 1`, so its Chebyshev series converges
absolutely on `[-1, 1]`, and the sum of the coefficients of degree greater than `n` is at most
`2 M / (ρⁿ (ρ - 1))`. This number bounds the error of the Chebyshev projection `f_n` on `[-1, 1]`,
and twice this number bounds the error of the interpolant `p_n` in the Chebyshev points
`cos (jπ/n)`, for every `n`, including `n = 0`, where `p₀` is the constant `f 1`.

## Main results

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

/-- The geometric series of the coefficient bounds of degree greater than `n`. -/
private theorem hasSum_two_mul_div_pow (hρ : 1 < ρ) (M : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * M / ρ ^ (k + (n + 1))) (2 * M / (ρ ^ n * (ρ - 1))) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have : 0 < ρ - 1 := sub_pos.2 hρ
  convert (hasSum_geometric_of_lt_one (inv_nonneg.2 hρ₀.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left
    (2 * M / ρ ^ (n + 1)) using 1
  · funext k
    rw [pow_add, inv_pow]
    field_simp
  · rw [pow_succ]
    field_simp

/-- The Chebyshev coefficients of a function differentiable and bounded on a Bernstein ellipse are
absolutely summable, and those of degree greater than `n` have sum at most
`2 M / (ρⁿ (ρ - 1))`. -/
private theorem summable_and_tsum_norm_chebyshevCoeff_le (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (n : ℕ) : Summable (fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖) ∧
      ∑' k, ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (n + 1))‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  have hle (m k : ℕ) :
      ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (m + 1))‖ ≤ 2 * M / ρ ^ (k + (m + 1)) := by
    simpa using norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hρ hf hM (k + (m + 1))
  have hs (m : ℕ) : Summable fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ f x) (k + (m + 1))‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle m) (hasSum_two_mul_div_pow hρ M m).summable
  have h := hasSum_two_mul_div_pow hρ M n
  exact ⟨(summable_nat_add_iff 1).1 (hs 0),
    ((hs n).tsum_le_tsum (hle n) h.summable).trans_eq h.tsum_eq⟩

/-- **Geometric convergence of Chebyshev projections** (Trefethen, Theorem 8.2). If `f` is complex
differentiable on `bernsteinEllipse ρ`, `ρ > 1`, and bounded there by `M`, then its Chebyshev
projection `f_n` satisfies `‖f - f_n‖ ≤ 2 M / (ρⁿ (ρ - 1))` on `[-1, 1]`, for every `n`. -/
theorem norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevProj (fun y : ℝ ↦ f y) n x‖ ≤ 2 * M / (ρ ^ n * (ρ - 1)) := by
  obtain ⟨hs, hle⟩ := summable_and_tsum_norm_chebyshevCoeff_le hρ hf hM n
  exact (norm_sub_chebyshevProj_le_tsum (continuousOn_ofReal_of_differentiableOn hρ hf)
    hs n hx).trans hle

/-- The case of a complete space of
`TauCeti.norm_sub_chebyshevInterp_le_of_differentiableOn_bernsteinEllipse`. -/
private theorem norm_sub_chebyshevInterp_le_of_completeSpace [CompleteSpace E]
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp (fun y : ℝ ↦ f y) n x‖ ≤ 4 * M / (ρ ^ n * (ρ - 1)) := by
  obtain ⟨hs, hle⟩ := summable_and_tsum_norm_chebyshevCoeff_le hρ hf hM n
  refine (norm_sub_chebyshevInterp_le_tsum (continuousOn_ofReal_of_differentiableOn hρ hf)
    hs n hx).trans ((mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq ?_)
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
