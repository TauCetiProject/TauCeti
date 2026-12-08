/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young

/-!
# Young's inequality for the derivative of a convolution

Convolution with a fixed compactly supported `C¹` kernel `f` gains one derivative on `Lᵖ`: since
the derivative falls on the kernel, `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`
(`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`). So mollification with a fixed kernel
turns convergence in `Lᵖ` into convergence in `W^{1,p}`. The constant is finite, so
`g ↦ D(f ⋆[L] g)` is bounded on `Lᵖ`
(`HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le`).

For a real kernel `k` and a field `g` of continuous linear maps, the convolution along
`precompR` of the scalar multiplication, in which form derivatives of convolutions with `k` are
computed, is the plain convolution along the scalar multiplication
(`TauCeti.convolution_precompR_lsmul`).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {G E E' F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E →L[ℝ] E' →L[ℝ] F) {f : G → E} {p : ℝ≥0∞}

/-- **Young's inequality for the derivative of a convolution.** If `f` is `C¹` with compact support
and `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`, then `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) (hg : MemLp g p μ) :
    eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤
      ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ := by
  have hloc : LocallyIntegrable g μ := hg.locallyIntegrable hp
  -- The derivative falls on `f`, so this is Young's inequality for the kernel `Df`.
  have hfderiv : fderiv ℝ (f ⋆[L, μ] g) = fderiv ℝ f ⋆[L.precompL G, μ] g :=
    funext fun x ↦ (hfc.hasFDerivAt_convolution_left L hf hloc x).fderiv
  rw [hfderiv]
  refine (eLpNorm_convolution_le (L.precompL G)
    (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable hg.aestronglyMeasurable hp).trans ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (norm_precompL_le G L)

/-- **Convolution with a compactly supported `C¹` kernel is bounded from `Lᵖ` to functions with
derivative in `Lᵖ`.** For `1 ≤ p ≤ ∞` there is a finite constant `K`, depending only on `L`, `f`
and the measure, with `‖D(f ⋆[L] g)‖_p ≤ K ‖g‖_p` for all `g ∈ Lᵖ`. The explicit constant is in
`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`. -/
theorem HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ g : G → E', MemLp g p μ →
      eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤ K * eLpNorm g p μ := by
  lift ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ to ℝ≥0 using ENNReal.mul_ne_top eNorm_ne_top
    ((hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hfc.fderiv ℝ)).eLpNorm_ne_top with K hK
  exact ⟨K, fun g hg ↦ hK ▸ hfc.eLpNorm_fderiv_convolution_left_le L hf hp hg⟩

namespace TauCeti

/-- Convolution of a real kernel with a field of continuous linear maps along `precompR` of the
scalar multiplication, the form in which derivatives of convolutions are computed, is the
convolution along the scalar multiplication of `E →L[ℝ] F`. -/
theorem convolution_precompR_lsmul {G E F : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : G → ℝ) (g : G → E →L[ℝ] F) :
    k ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E, μ] g = k ⋆[lsmul ℝ ℝ, μ] g := by
  funext x
  simp only [convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  ext v
  simp only [precompR_apply, compL_apply, comp_apply, lsmul_apply, smul_apply]

end TauCeti
