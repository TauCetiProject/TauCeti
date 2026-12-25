/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Grand
import TauCeti.Analysis.Convolution.Dilation
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Dilations and the maximal functions of the real Hardy space

Let `μ` be an additive Haar measure on a real space `E` of finite dimension `n`, and let
`f_s(y) = (s ^ n)⁻¹ • f (s⁻¹ • y)` be the `L¹`-normalized dilation of `f : E → F` by `s > 0`. The
smooth maximal function satisfies `M_φ (f_s) x = (s ^ n)⁻¹ * M_φ f (s⁻¹ • x)`, see
`TauCeti.smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`. This file proves the same
equation for the nontangential smooth and for the grand maximal function, and deduces that the
integrals over `E` of all three do not change when `f` is replaced by `f_s`.

## Main results

* `TauCeti.nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul` and
  `TauCeti.grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`: dilation equivariance.
* `TauCeti.lintegral_smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`,
  `TauCeti.lintegral_nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul` and
  `TauCeti.lintegral_grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`: invariance of the
  integrals.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- **`L¹`-dilation equivariance** of the nontangential smooth maximal function:
`M^*_{α, φ} (f_s) x = (s ^ n)⁻¹ * M^*_{α, φ} f (s⁻¹ • x)` for `s > 0` and every aperture `α`. -/
theorem nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (α : ℝ) (φ : E → 𝕜)
    (f : E → F) {s : ℝ} (hs : 0 < s) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        nontangentialSmoothMaximalFunction μ α φ f (s⁻¹ • x) := by
  have hdist (y : E) : dist (s⁻¹ • y) (s⁻¹ • x) = s⁻¹ * dist y x := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  refine le_antisymm (nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy => ?_) ?_
  · rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs t y, eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]
    gcongr
    refine eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f (div_pos ht hs) ?_
    rw [hdist, inv_mul_eq_div, ← mul_div_assoc]
    gcongr
  · simp only [nontangentialSmoothMaximalFunction_def μ α φ f, ENNReal.mul_iSup]
    refine iSup₂_le fun r hr => iSup₂_le fun z hz => ?_
    have hy : dist (s • z) x < α * (s * r) := by
      rw [← inv_smul_smul₀ hs.ne' z, hdist, inv_mul_lt_iff₀ hs] at hz
      exact hz.trans_eq (mul_left_comm _ _ _)
    refine le_trans (le_of_eq ?_)
      (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ _ (mul_pos hs hr) hy)
    rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs (s * r) (s • z),
      mul_div_cancel_left₀ r hs.ne', inv_smul_smul₀ hs.ne', eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]

variable (𝕜) in
/-- **`L¹`-dilation equivariance** of the grand maximal function:
`𝓜_N (f_s) x = (s ^ n)⁻¹ * 𝓜_N f (s⁻¹ • x)` for `s > 0`. -/
theorem grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (N : ℕ) (f : E → F) {s : ℝ}
    (hs : 0 < s) (x : E) :
    grandMaximalFunction 𝕜 μ N (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * grandMaximalFunction 𝕜 μ N f (s⁻¹ • x) := by
  simp only [grandMaximalFunction_def, ENNReal.mul_iSup,
    nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul _ _ f hs]

/-- The integral of the smooth maximal function is invariant under the `L¹`-normalized dilations
`f_s`, `s > 0`. -/
theorem lintegral_smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (φ : E → 𝕜)
    (f : E → F) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, smoothMaximalFunction μ φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x ∂μ =
      ∫⁻ x, smoothMaximalFunction μ φ f x ∂μ := by
  simp only [smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul φ f hs]
  exact lintegral_ofReal_inv_pow_finrank_mul_comp_inv_smul hs _

/-- The integral of the nontangential smooth maximal function, of any aperture `α`, is invariant
under the `L¹`-normalized dilations `f_s`, `s > 0`. -/
theorem lintegral_nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (α : ℝ)
    (φ : E → 𝕜) (f : E → F) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, nontangentialSmoothMaximalFunction μ α φ
        (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x ∂μ =
      ∫⁻ x, nontangentialSmoothMaximalFunction μ α φ f x ∂μ := by
  simp only [nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul α φ f hs]
  exact lintegral_ofReal_inv_pow_finrank_mul_comp_inv_smul hs _

variable (𝕜) in
/-- The integral of the grand maximal function is invariant under the `L¹`-normalized dilations
`f_s`, `s > 0`. -/
theorem lintegral_grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (N : ℕ) (f : E → F)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, grandMaximalFunction 𝕜 μ N (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x ∂μ =
      ∫⁻ x, grandMaximalFunction 𝕜 μ N f x ∂μ := by
  simp only [grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul 𝕜 N f hs]
  exact lintegral_ofReal_inv_pow_finrank_mul_comp_inv_smul hs _

end TauCeti
