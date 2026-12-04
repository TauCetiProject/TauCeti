/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# `Lᵖ` norms of the derivatives of a postcomposition

For a function `f` of class `C^N` and `n ≤ N`, the `n`-th derivative of `g ∘ f` is
`g ∘ Dⁿ f` (`ContinuousLinearMap.iteratedFDeriv_comp_left`). So postcomposition with a linear
isometry `g` does not change the `Lᵖ` norm of `Dⁿ f`
(`LinearIsometry.eLpNorm_iteratedFDeriv_comp_left`,
`LinearIsometry.lpNorm_iteratedFDeriv_comp_left`).
These are the `Lᵖ` forms of `LinearIsometry.norm_iteratedFDeriv_comp_left`; they compare Sobolev
type norms of a function and of its image in a larger space, such as a factor of a product.
Postcomposition with a continuous linear map `g` multiplies these norms by at most `‖g‖`
(`ContinuousLinearMap.eLpNorm_iteratedFDeriv_comp_left_le`,
`ContinuousLinearMap.lpNorm_iteratedFDeriv_comp_left_le`).
-/

public section

open MeasureTheory

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {N : WithTop ℕ∞} {n : ℕ} {f : E → F}

/-- Postcomposition with a linear isometry preserves the `eLpNorm` of the derivatives of order at
most the smoothness of a function. -/
theorem LinearIsometry.eLpNorm_iteratedFDeriv_comp_left (g : F →ₗᵢ[𝕜] G) (hf : ContDiff 𝕜 N f)
    (hn : n ≤ N) (p : ENNReal) (μ : Measure E) :
    eLpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ = eLpNorm (iteratedFDeriv 𝕜 n f) p μ := by
  let Φ := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ E) F G
    g.toContinuousLinearMap
  rw [show iteratedFDeriv 𝕜 n (g ∘ f) = fun x ↦ Φ (iteratedFDeriv 𝕜 n f x) from
    funext fun x ↦ (g.toContinuousLinearMap.iteratedFDeriv_comp_left hf.contDiffAt hn).trans
      (ContinuousLinearMap.compContinuousMultilinearMapL_apply ..).symm]
  refine (AddMonoidHomClass.isometry_of_norm Φ fun M ↦ ?_).eLpNorm_comp_of_map_zero
    (map_zero Φ) _ p μ
  rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  exact g.norm_compContinuousMultilinearMap M

/-- Postcomposition with a linear isometry preserves the `Lᵖ` norm of the derivatives of order at
most the smoothness of a function. -/
theorem LinearIsometry.lpNorm_iteratedFDeriv_comp_left (g : F →ₗᵢ[𝕜] G) (hf : ContDiff 𝕜 N f)
    (hn : n ≤ N) (p : ENNReal) (μ : Measure E) :
    lpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ = lpNorm (iteratedFDeriv 𝕜 n f) p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, g.eLpNorm_iteratedFDeriv_comp_left hf hn]

/-- Postcomposition with a continuous linear map `g` multiplies the `eLpNorm` of the derivatives of
order at most the smoothness of a function by at most `‖g‖`. -/
theorem ContinuousLinearMap.eLpNorm_iteratedFDeriv_comp_left_le (g : F →L[𝕜] G)
    (hf : ContDiff 𝕜 N f) (hn : n ≤ N) {μ : Measure E}
    (hfm : AEStronglyMeasurable (iteratedFDeriv 𝕜 n f) μ) (p : ENNReal) :
    eLpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ ≤ ‖g‖₊ • eLpNorm (iteratedFDeriv 𝕜 n f) p μ := by
  let Φ := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ E) F G g
  rw [show iteratedFDeriv 𝕜 n (g ∘ f) = fun x ↦ Φ (iteratedFDeriv 𝕜 n f x) from
    funext fun x ↦ (g.iteratedFDeriv_comp_left hf.contDiffAt hn).trans
      (ContinuousLinearMap.compContinuousMultilinearMapL_apply ..).symm]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Φ.continuous.comp_aestronglyMeasurable hfm)
    (ae_of_all _ fun x ↦ ?_) p
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  exact g.norm_compContinuousMultilinearMap_le _

/-- Postcomposition with a continuous linear map `g` multiplies the `Lᵖ` norm of the derivatives of
order at most the smoothness of a function by at most `‖g‖`, when that derivative is in `Lᵖ`. -/
theorem ContinuousLinearMap.lpNorm_iteratedFDeriv_comp_left_le (g : F →L[𝕜] G)
    (hf : ContDiff 𝕜 N f) (hn : n ≤ N) {p : ENNReal} {μ : Measure E}
    (hfm : MemLp (iteratedFDeriv 𝕜 n f) p μ) :
    lpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ ≤ ‖g‖ * lpNorm (iteratedFDeriv 𝕜 n f) p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc _ ≤ (‖g‖₊ • eLpNorm (iteratedFDeriv 𝕜 n f) p μ).toReal :=
        ENNReal.toReal_mono (by
            rw [ENNReal.smul_def, smul_eq_mul]
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfm.eLpNorm_ne_top)
          (g.eLpNorm_iteratedFDeriv_comp_left_le hf hn hfm.aestronglyMeasurable p)
    _ = _ := by
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]
