/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating series in powers of a continuous real function

`IntervalIntegrable.hasSum_integral_pow_mul` integrates a complex series in powers of a
continuous real function against an integrable weight. Absolute convergence at a point where
the base has maximal absolute value supplies an integrable bound for the whole interval.

The proof generalizes `IntervalIntegrable.hasSum_integral_sin_pow_mul`, adapted from
`hasSum_integral_sinPow` in `DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams'
lean-DLMF (Apache-2.0).
-/

public section

open MeasureTheory Set

/-- Termwise integration of `f(t) = ∑ₖ cₖ φ(t)^{pₖ}` against an integrable weight `g` on
`[a, b]`, for a real function `φ` continuous on that interval. Unconditional convergence at a
point maximizing `|φ|` supplies the summable bound. -/
theorem IntervalIntegrable.hasSum_integral_pow_mul {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (uIcc a b))
    {c : ℕ → ℂ} (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ t ∈ uIcc a b, HasSum (fun k => c k * (φ t : ℂ) ^ p k) (f t)) :
    HasSum (fun k => c k * ∫ t in a..b, (φ t : ℂ) ^ p k * g t)
      (∫ t in a..b, g t * f t) := by
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hφ.abs
  have hc : Summable fun k => ‖c k‖ * |φ θ₀| ^ p k :=
    (summable_norm_iff.2 (hf θ₀ hθ₀).summable).congr fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => ‖c k‖ * |φ θ₀| ^ p k * ‖g θ‖) (fun k => ?_)
    (fun k => Filter.Eventually.of_forall fun θ hθ => ?_)
    (Filter.Eventually.of_forall fun θ _ => hc.mul_right _) ?_
    (Filter.Eventually.of_forall fun θ hθ =>
      ((hf θ (uIoc_subset_uIcc hθ)).mul_left (g θ)).congr_fun fun k => by ring)
  · exact ((hg.continuousOn_mul
      ((Complex.continuous_ofReal.comp_continuousOn hφ).pow (p k))).const_mul (c k)).def'.1
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    gcongr ‖c k‖ * ?_ ^ p k * ‖g θ‖
    exact isMaxOn_iff.1 hmax θ (uIoc_subset_uIcc hθ)
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _
