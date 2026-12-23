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

* `MeasureTheory.convolution_neg`: `f ⋆[L, μ] (-g) = -(f ⋆[L, μ] g)`.
* `MeasureTheory.convolution_congr_ae_right`: a.e.-equal right arguments give equal convolutions
  under an additively left-invariant, negation-invariant measure.
* `MeasureTheory.eNorm_convolution_smul`, `MeasureTheory.eNorm_convolution_add_le`: extended-norm
  forms of homogeneity and subadditivity in the right argument.
-/

public section

open scoped Convolution

namespace MeasureTheory

section General

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] [AddGroup G]

/-- Convolution is odd in its right argument. -/
@[simp] theorem convolution_neg (L : E →L[𝕜] E' →L[𝕜] F) (μ : Measure G) (f : G → E) (g : G → E') :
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

/-- Scalars pull out of the extended norm of a convolution as `‖c‖ₑ`. -/
theorem eNorm_convolution_smul (L : E →L[𝕜] E' →L[𝕜] F) (μ : Measure G) (f : G → E) (c : 𝕜)
    (g : G → E') (x : G) :
    ‖(f ⋆[L, μ] (c • g)) x‖ₑ = ‖c‖ₑ * ‖(f ⋆[L, μ] g) x‖ₑ := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  simpa [eNorm_smul] using
    congrArg (‖· x‖ₑ) (convolution_smul (L := L) (μ := μ) (f := f) (g := g) (y := c))

/-- The extended norm of a convolution is subadditive in the right argument wherever both
convolutions exist. -/
theorem eNorm_convolution_add_le {L : E →L[𝕜] E' →L[𝕜] F} {μ : Measure G} {f : G → E}
    {g₁ g₂ : G → E'} {x : G} (hg₁ : ConvolutionExistsAt f g₁ x L μ)
    (hg₂ : ConvolutionExistsAt f g₂ x L μ) :
    ‖(f ⋆[L, μ] (g₁ + g₂)) x‖ₑ ≤ ‖(f ⋆[L, μ] g₁) x‖ₑ + ‖(f ⋆[L, μ] g₂) x‖ₑ := by
  rw [hg₁.distrib_add hg₂]
  exact eNorm_add_le _ _

end General

end MeasureTheory
