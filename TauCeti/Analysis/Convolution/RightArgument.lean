/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Convolution in the right argument

Elementary facts about `f ⋆[L, μ] g` as a function of the right argument `g`.

## Main declarations

* `MeasureTheory.convolution_neg_right`: `f ⋆[L, μ] (-g) = -(f ⋆[L, μ] g)`.
* `MeasureTheory.convolution_congr_ae_right`: a.e.-equal right arguments give equal convolutions
  under an additively left-invariant, negation-invariant measure.
* `MeasureTheory.eNorm_convolution_smul`, `MeasureTheory.eNorm_convolution_add_le`: extended-norm
  forms of homogeneity and subadditivity for convolution against `lsmul 𝕜 𝕜`.
-/

public section

open ContinuousLinearMap
open scoped Convolution

namespace MeasureTheory

section General

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] [AddGroup G]

/-- Convolution is odd in its right argument. -/
theorem convolution_neg_right (L : E →L[𝕜] E' →L[𝕜] F) (μ : Measure G) (f : G → E) (g : G → E') :
    f ⋆[L, μ] (-g) = -(f ⋆[L, μ] g) := by
  ext x
  simp [convolution_def, integral_neg]

/-- A.e.-equal right arguments give equal convolutions under an additively left-invariant,
negation-invariant measure. -/
theorem convolution_congr_ae_right {L : E →L[𝕜] E' →L[𝕜] F} {μ : Measure G} [MeasurableAdd G]
    [MeasurableNeg G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : G → E} {g g' : G → E'}
    (h : g =ᵐ[μ] g') : f ⋆[L, μ] g = f ⋆[L, μ] g' := by
  ext x
  simp only [convolution_def]
  refine integral_congr_ae ?_
  exact ((Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae h).mono fun y hy => by
    dsimp only; rw [hy]

end General

section LSMul

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- Scalars pull out of the extended norm of a convolution against `lsmul 𝕜 𝕜` as `‖c‖ₑ`. -/
theorem eNorm_convolution_smul [NormedSpace ℝ 𝕜] (μ : Measure E) (ψ : E → 𝕜) (c : 𝕜)
    (f : E → F) (x : E) :
    ‖(ψ ⋆[lsmul 𝕜 𝕜, μ] (c • f)) x‖ₑ = ‖c‖ₑ * ‖(ψ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  simpa [eNorm_smul] using
    congrArg (‖· x‖ₑ) (convolution_smul (L := lsmul 𝕜 𝕜) (μ := μ) (f := ψ) (g := f) (y := c))

/-- The extended norm of a convolution against `lsmul 𝕜 𝕜` is subadditive in the right argument
wherever both convolutions exist. -/
theorem eNorm_convolution_add_le {μ : Measure E} {ψ : E → 𝕜} {f g : E → F} {x : E}
    (hf : ConvolutionExistsAt ψ f x (lsmul 𝕜 𝕜) μ)
    (hg : ConvolutionExistsAt ψ g x (lsmul 𝕜 𝕜) μ) :
    ‖(ψ ⋆[lsmul 𝕜 𝕜, μ] (f + g)) x‖ₑ ≤
      ‖(ψ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ + ‖(ψ ⋆[lsmul 𝕜 𝕜, μ] g) x‖ₑ := by
  rw [hf.distrib_add hg]
  exact eNorm_add_le _ _

end LSMul

end MeasureTheory
