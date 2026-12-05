/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.IntegrableUniqueness

/-!
# The inverse Fourier image of `L¹`

On a finite-dimensional real inner product space `V`, the inverse Fourier transform of an
integrable function `v : V → E` is a bounded continuous function, and Mathlib packages this as the
continuous linear map `Real.Lp.fourierTransformInvCLM : L¹(V; E) →L[ℂ] (V →ᵇ E)`. This file shows
that this map is injective, so that every function in its range has a unique integrable *datum*
`v`; the inverse Fourier image of `L¹` can therefore be normed by the `L¹` norm of the datum. It
also identifies the datum with the Fourier integral wherever the latter is defined: if `𝓕⁻ v` is
itself integrable, then `𝓕 (𝓕⁻ v) = v` almost everywhere. This is Fourier inversion without any
continuity hypothesis on `v`, in contrast to Mathlib's pointwise
`MeasureTheory.Integrable.fourier_fourierInv_eq`.

Finally, the inverse Fourier image is stable under convolution with integrable functions: for a
bounded complex bilinear map `B` and integrable `u` and `v`,

`u ⋆[B] 𝓕⁻ v = 𝓕⁻ (ξ ↦ B (𝓕 u ξ) (v ξ))`,

and the datum on the right is again integrable. This is the form in which Fourier multipliers act
on inverse Fourier transforms of integrable functions, for instance when a frequency cutoff is
removed by subtracting a convolution.

## Main results

* `MeasureTheory.Integrable.integral_bilin_fourier_eq`,
  `MeasureTheory.Integrable.integral_bilin_fourierInv_eq`: the Fourier transform and its inverse
  are self-dual for a bounded bilinear pairing of two integrable functions.
* `MeasureTheory.Integrable.ae_eq_of_fourierInv_eq`: integrable functions with the same inverse
  Fourier transform agree almost everywhere.
* `Real.Lp.fourierTransformCLM_injective`, `Real.Lp.fourierTransformInvCLM_injective`: the Fourier
  transform and its inverse are injective on `L¹`.
* `MeasureTheory.Integrable.fourier_fourierInv_ae_eq`,
  `MeasureTheory.Integrable.fourierInv_fourier_ae_eq`: almost-everywhere Fourier inversion for an
  integrable function with integrable transform.
* `Real.convolution_fourierInv_eq`: the convolution of an integrable function with the inverse
  Fourier transform of an integrable function.

## References

The self-duality is Mathlib's `VectorFourier.integral_bilin_fourierIntegral_eq_flip`, and the
uniqueness argument tests against Schwartz functions, which Mathlib's Fourier transform maps onto
themselves, as in `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero`.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff FourierTransform RealInnerProductSpace

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace MeasureTheory.Integrable

section Duality

variable [CompleteSpace E] [CompleteSpace F] {f : V → E} {g : V → F}

/-- **Self-duality of the Fourier transform** for integrable functions and a bounded bilinear
pairing: `∫ M (𝓕 f ξ) (g ξ) dξ = ∫ M (f x) (𝓕 g x) dx`. -/
theorem integral_bilin_fourier_eq (hf : Integrable f) (hg : Integrable g)
    (M : E →L[ℂ] F →L[ℂ] G) :
    ∫ ξ, M (𝓕 f ξ) (g ξ) = ∫ x, M (f x) (𝓕 g x) := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip M (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hg

/-- **Self-duality of the inverse Fourier transform** for integrable functions and a bounded
bilinear pairing: `∫ M (𝓕⁻ f ξ) (g ξ) dξ = ∫ M (f x) (𝓕⁻ g x) dx`. -/
theorem integral_bilin_fourierInv_eq (hf : Integrable f) (hg : Integrable g)
    (M : E →L[ℂ] F →L[ℂ] G) :
    ∫ ξ, M (𝓕⁻ f ξ) (g ξ) = ∫ x, M (f x) (𝓕⁻ g x) := by
  rw [Real.fourierInv_eq_fourier_comp_neg, (hf.comp_neg).integral_bilin_fourier_eq hg M,
    ← integral_neg_eq_self]
  simp only [neg_neg, Real.fourierInv_eq_fourier_neg]

end Duality

variable [CompleteSpace E] {f g : V → E}

/-- Integrable functions with the same inverse Fourier transform agree almost everywhere. -/
theorem ae_eq_of_fourierInv_eq (hf : Integrable f) (hg : Integrable g) (h : 𝓕⁻ f = 𝓕⁻ g) :
    f =ᵐ[volume] g := by
  refine hf.ae_eq_of_fourier_eq hg (funext fun ξ ↦ ?_)
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using congrFun h (-ξ)

/-- **Fourier inversion almost everywhere.** If `v` is integrable and so is its inverse Fourier
transform, then the Fourier transform of `𝓕⁻ v` is `v` almost everywhere. No continuity of `v` is
assumed; compare `MeasureTheory.Integrable.fourier_fourierInv_eq`. -/
theorem fourier_fourierInv_ae_eq (hf : Integrable f) (hf' : Integrable (𝓕⁻ f)) :
    𝓕 (𝓕⁻ f) =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq hf'.continuous_fourier.locallyIntegrable
    hf.locallyIntegrable fun φ hφ hφc ↦ ?_
  -- Test against the complex Schwartz function `φ` and move both transforms across the pairing.
  have hφC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let φS : SchwartzMap V ℂ := (hφc.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap hφC
  have hφS : ∀ x, φS x = (φ x : ℂ) := fun x ↦ by simp [φS]
  have h₁ := ((𝓕 φS).integrable (μ := volume)).integral_bilin_fourierInv_eq hf (lsmul ℂ ℂ)
  have h₂ := (φS.integrable (μ := volume)).integral_bilin_fourier_eq hf' (lsmul ℂ ℂ)
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h₁
  simp only [lsmul_apply, ← SchwartzMap.fourier_coe] at h₁ h₂
  simp only [hφS, Complex.coe_smul] at h₁ h₂
  rw [← h₂, h₁]

/-- **Fourier inversion almost everywhere.** If `f` is integrable and so is its Fourier transform,
then the inverse Fourier transform of `𝓕 f` is `f` almost everywhere. No continuity of `f` is
assumed; compare `MeasureTheory.Integrable.fourierInv_fourier_eq`. -/
theorem fourierInv_fourier_ae_eq (hf : Integrable f) (hf' : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hinv : Integrable (𝓕⁻ f) := by
    rw [funext (Real.fourierInv_eq_fourier_neg f)]
    exact hf'.comp_neg
  rw [← Real.fourierInv_comm]
  exact hf.fourier_fourierInv_ae_eq hinv

end MeasureTheory.Integrable

namespace Real.Lp

variable [CompleteSpace E]

/-- The Fourier transform is injective on `L¹`. -/
theorem fourierTransformCLM_injective : Function.Injective (Lp.fourierTransformCLM V E) := by
  intro f g h
  refine Lp.ext ((L1.integrable_coeFn f).ae_eq_of_fourier_eq (L1.integrable_coeFn g) ?_)
  ext ξ
  simpa using DFunLike.congr_fun h ξ

/-- The inverse Fourier transform is injective on `L¹`: a function in the inverse Fourier image
of `L¹` has a unique integrable datum. -/
theorem fourierTransformInvCLM_injective : Function.Injective (Lp.fourierTransformInvCLM V E) := by
  intro f g h
  refine Lp.ext ((L1.integrable_coeFn f).ae_eq_of_fourierInv_eq (L1.integrable_coeFn g) ?_)
  ext x
  simpa using DFunLike.congr_fun h x

end Real.Lp

namespace Real

variable [CompleteSpace E] [CompleteSpace F] {u : V → E} {v : V → F}

/-- **Convolution with an inverse Fourier transform.** For a bounded bilinear map `B` and
integrable `u` and `v`, the convolution of `u` with `𝓕⁻ v` is the inverse Fourier transform of
`ξ ↦ B (𝓕 u ξ) (v ξ)`. This datum is again integrable, since `𝓕 u` is bounded by `∫ ‖u‖`
(`ContinuousLinearMap.integrable_of_bilin_of_bdd_left`). -/
theorem convolution_fourierInv_eq (B : E →L[ℂ] F →L[ℂ] G) (hu : Integrable u)
    (hv : Integrable v) (x : V) :
    (u ⋆[B] 𝓕⁻ v) x = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
  -- Translating `u` by `x` multiplies its Fourier transform by the character `𝐞 ⟪·, x⟫`.
  have htr : ∀ ξ, 𝐞 ⟪ξ, x⟫ • 𝓕 u ξ = 𝓕 (fun y ↦ u (y - -x)) ξ := fun ξ ↦ by
    rw [TauCeti.fourier_comp_sub_const, inner_neg_left, neg_neg, real_inner_comm]
  calc (u ⋆[B] 𝓕⁻ v) x = ∫ y, B (u y) (𝓕 v (y - x)) := by
        simp only [convolution_def, fourierInv_eq_fourier_neg, neg_sub]
    _ = ∫ y, B (u (y - -x)) (𝓕 v y) := by
        rw [← integral_sub_right_eq_self _ (-x)]
        simp only [sub_neg_eq_add, add_sub_cancel_right]
    _ = ∫ ξ, B (𝓕 (fun y ↦ u (y - -x)) ξ) (v ξ) :=
        ((hu.comp_sub_right (-x)).integral_bilin_fourier_eq hv B).symm
    _ = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
        simp only [fourierInv_eq, ← htr, Circle.smul_def, map_smul, smul_apply]

end Real
