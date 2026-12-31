/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# `Lᵖ` norms of the derivatives of a postcomposition

For a function `f` of class `C^N` and `n ≤ N`, the `n`-th derivative of `g ∘ f` is
`g ∘ Dⁿ f` (`ContinuousLinearMap.iteratedFDeriv_comp_left`). So postcomposition with a linear
isometry `g` does not change the `Lᵖ` norm of `Dⁿ f`
(`LinearIsometry.eLpNorm_iteratedFDeriv_comp_left`,
`LinearIsometry.lpNorm_iteratedFDeriv_comp_left`).
These are the `Lᵖ` forms of `LinearIsometry.norm_iteratedFDeriv_comp_left`; they compare Sobolev
type norms of a function and of its image in a larger space, such as a factor of a product.

Postcomposition with a continuous linear map `g` keeps `Dⁿ f` in `Lᵖ`
(`ContinuousLinearMap.memLp_iteratedFDeriv_comp_left`) and multiplies its `Lᵖ` norm by at most
`‖g‖` (`ContinuousLinearMap.lpNorm_iteratedFDeriv_comp_left_le`), the `Lᵖ` form of
`ContinuousLinearMap.norm_iteratedFDeriv_comp_left`. With `g` a coordinate projection, this
bounds the Sobolev type norms of the coordinates of a vector-valued function by those of the
function.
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
    funext fun x ↦ g.toContinuousLinearMap.iteratedFDeriv_comp_left hf.contDiffAt hn]
  exact (AddMonoidHomClass.isometry_of_norm Φ fun M ↦ g.norm_compContinuousMultilinearMap M)
    |>.eLpNorm_comp_of_map_zero (map_zero Φ) _ p μ

/-- Postcomposition with a linear isometry preserves the `Lᵖ` norm of the derivatives of order at
most the smoothness of a function. -/
theorem LinearIsometry.lpNorm_iteratedFDeriv_comp_left (g : F →ₗᵢ[𝕜] G) (hf : ContDiff 𝕜 N f)
    (hn : n ≤ N) (p : ENNReal) (μ : Measure E) :
    lpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ = lpNorm (iteratedFDeriv 𝕜 n f) p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, g.eLpNorm_iteratedFDeriv_comp_left hf hn]

/-- Postcomposition with a continuous linear map keeps the derivatives of order at most the
smoothness of a function in `Lᵖ`. -/
theorem ContinuousLinearMap.memLp_iteratedFDeriv_comp_left (g : F →L[𝕜] G) (hf : ContDiff 𝕜 N f)
    (hn : n ≤ N) {p : ENNReal} {μ : Measure E} (hm : MemLp (iteratedFDeriv 𝕜 n f) p μ) :
    MemLp (iteratedFDeriv 𝕜 n (g ∘ f)) p μ := by
  rw [show iteratedFDeriv 𝕜 n (g ∘ f) = fun x ↦
      ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ E) F G g
        (iteratedFDeriv 𝕜 n f x) from
    funext fun x ↦ g.iteratedFDeriv_comp_left hf.contDiffAt hn]
  exact ContinuousLinearMap.comp_memLp' _ hm

/-- Postcomposition with a continuous linear map `g` multiplies the `Lᵖ` norm of the derivatives
of order at most the smoothness of a function by at most `‖g‖`, when they lie in `Lᵖ`. -/
theorem ContinuousLinearMap.lpNorm_iteratedFDeriv_comp_left_le (g : F →L[𝕜] G)
    (hf : ContDiff 𝕜 N f) (hn : n ≤ N) {p : ENNReal} {μ : Measure E}
    (hm : MemLp (iteratedFDeriv 𝕜 n f) p μ) :
    lpNorm (iteratedFDeriv 𝕜 n (g ∘ f)) p μ ≤ ‖g‖ * lpNorm (iteratedFDeriv 𝕜 n f) p μ :=
  lpNorm_le_mul_lpNorm_of_ae_le_mul (g.memLp_iteratedFDeriv_comp_left hf hn hm).aestronglyMeasurable
    hm (ae_of_all _ fun _ ↦ g.norm_iteratedFDeriv_comp_left hf.contDiffAt hn)
