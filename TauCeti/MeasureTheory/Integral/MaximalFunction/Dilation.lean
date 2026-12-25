/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Grand
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Dilations and the integrals of the maximal functions of the real Hardy space

Let `μ` be an additive Haar measure on a real space `E` of finite dimension `n`, and let
`f_s(y) = (s ^ n)⁻¹ • f (s⁻¹ • y)` be the `L¹`-normalized dilation of `f : E → F` by `s > 0`. The
smooth, the nontangential smooth and the grand maximal function all satisfy
`M (f_s) x = (s ^ n)⁻¹ * M f (s⁻¹ • x)`, see
`TauCeti.smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`,
`TauCeti.nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul` and
`TauCeti.grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`. This file deduces that the
integrals over `E` of all three do not change when `f` is replaced by `f_s`.

## Main results

* `TauCeti.lintegral_smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`,
  `TauCeti.lintegral_nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul` and
  `TauCeti.lintegral_grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`: invariance of the
  integrals under `f ↦ f_s`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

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
