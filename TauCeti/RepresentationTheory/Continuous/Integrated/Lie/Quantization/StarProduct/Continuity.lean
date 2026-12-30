/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.StarProduct.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Distribution.SchwartzSpace.Complete
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.LocallyConvex.Barrelled

/-!
# Continuity of the cutoff star product

The cutoff star product of Schwartz symbols on the imaginary dual of a real Lie algebra is a
jointly continuous complex bilinear operation for cutoffs supported sufficiently near the origin.
The values are Schwartz by smooth fiber integration under the local group law. Evaluations are
continuous in each input because they integrate a tensor product of Fourier transforms against a
fixed smooth compactly supported weight. The closed graph and Banach–Steinhaus theorems then give
joint continuity for the Schwartz topology.

The product is the one of Nelson and Venkatesh, *The orbit method and analysis of automorphic
forms*, Acta Math. 226 (2021), (2.4).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff FourierTransform InnerProductSpace Manifold SchwartzMap Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G]

/-- At a fixed frequency the cutoff star product is a continuous linear functional of the
tensor product of the Fourier kernels. -/
private theorem exists_starProduct_evalCLM {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul 𝓘(ℝ, E) G) Ω)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ×ˢ tsupport χ ⊆ Ω) (η : E) :
    ∃ L : 𝓢(E × E, ℂ) →L[ℂ] ℂ, ∀ a b : 𝓢(E, ℂ),
      L (SchwartzMap.prodSMul (𝓕 a) (𝓕 b)) = starProduct G χ a b η := by
  let cut : E × E → ℂ := fun p ↦ (χ p.1 : ℂ) * (χ p.2 : ℂ)
  let phase : E × E → ℂ := fun p ↦ (𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G p, η⟫_ℝ : ℂ)
  let weight : E × E → ℂ := fun p ↦ cut p * phase p
  have hcut : ContDiff ℝ ∞ cut := by
    have hc := Complex.ofRealCLM.contDiff.comp hχ
    exact (hc.comp contDiff_fst).mul (hc.comp contDiff_snd)
  have hcoe_support : tsupport (fun x ↦ (χ x : ℂ)) ⊆ tsupport χ :=
    tsupport_comp_subset Complex.ofReal_zero χ
  have hcut_support : tsupport cut ⊆ tsupport χ ×ˢ tsupport χ := by
    intro p hp
    exact ⟨hcoe_support (tsupport_comp_subset_preimage _ continuous_fst
      (tsupport_mul_subset_left hp)),
      hcoe_support (tsupport_comp_subset_preimage _ continuous_snd
        (tsupport_mul_subset_right hp))⟩
  have hweight_support : tsupport weight ⊆ tsupport χ ×ˢ tsupport χ :=
    (tsupport_mul_subset_left (f := cut) (g := phase)).trans hcut_support
  have hphase : ContDiffOn ℝ ∞ phase Ω :=
    (hsmooth.inner ℝ contDiffOn_const).fourierChar
  have hweight : ContDiff ℝ ∞ weight :=
    (hcut.contDiffOn.mul hphase).contDiff_of_tsupport_subset hΩ (hweight_support.trans hχΩ)
  have hweightc : HasCompactSupport weight :=
    (hχc.isCompact.prod hχc.isCompact).of_isClosed_subset (isClosed_tsupport _) hweight_support
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨SchwartzMap.integralCLM ℂ volume ∘L SchwartzMap.smulLeftCLM ℂ weight, fun a b ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply, starProduct_def]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hweightc.hasTemperateGrowth hweight),
    SchwartzMap.prodSMul_apply, SchwartzMap.fourier_coe, smul_eq_mul, weight, cut, phase]
  ac_rfl

/-- If the cutoff is smooth and compactly supported and the local group law is a smooth
submersion on an open set containing the product of the cutoff support with itself, the
cutoff star product is a jointly continuous complex bilinear map on Schwartz symbols. -/
theorem exists_continuous_bilinear_starProduct {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul 𝓘(ℝ, E) G) Ω)
    (hsurj : ∀ p ∈ Ω, Function.Surjective (fderiv ℝ (mulInvariantLocalMul 𝓘(ℝ, E) G) p))
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ×ˢ tsupport χ ⊆ Ω) :
    ∃ B : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ),
      (Continuous fun p : 𝓢(E, ℂ) × 𝓢(E, ℂ) ↦ B p.1 p.2) ∧
      ∀ a b : 𝓢(E, ℂ), (B a b : E → ℂ) = starProduct G χ a b := by
  choose c hc using exists_schwartzMap_starProduct G hΩ hsmooth hsurj hχ hχc hχΩ
  choose L hL using exists_starProduct_evalCLM G hΩ hsmooth hχ hχc hχΩ
  let F := SchwartzMap.fourierTransformCLM ℂ (V := E) (E := ℂ)
  have heval (a b : 𝓢(E, ℂ)) (η : E) :
      c a b η = L η (SchwartzMap.prodSMul (F a) (F b)) := by
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply, hL, ← hc]
  let B := LinearMap.mk₂ ℂ c
    (fun a₁ a₂ b ↦ SchwartzMap.ext fun η ↦ by simp [heval])
    (fun r a b ↦ SchwartzMap.ext fun η ↦ by simp [heval])
    (fun a b₁ b₂ ↦ SchwartzMap.ext fun η ↦ by simp [heval])
    (fun r a b ↦ SchwartzMap.ext fun η ↦ by simp [heval])
  have hB (a b : 𝓢(E, ℂ)) (η : E) :
      B a b η = L η (SchwartzMap.prodSMul (F a) (F b)) := heval a b η
  refine ⟨B, ?_, fun a b ↦ hc a b⟩
  let coeSchwartz : 𝓢(E, ℂ) → E → ℂ := fun u ↦ ⇑u
  have hcoe : Continuous coeSchwartz :=
    continuous_pi fun η ↦ ((BoundedContinuousFunction.evalCLM ℂ η).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E ℂ)).continuous
  have : PolynormableSpace ℂ 𝓢(E, ℂ) :=
    (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace
  refine B.continuous_uncurry_of_injective hcoe DFunLike.coe_injective ?_ ?_
  · intro b
    refine continuous_pi fun η ↦ ?_
    simpa only [coeSchwartz, hB, SchwartzMap.prodSMulRightCLM_apply, Function.comp_def] using
      (L η).continuous.comp ((SchwartzMap.prodSMulRightCLM (F b)).continuous.comp F.continuous)
  · intro a
    refine continuous_pi fun η ↦ ?_
    simpa only [coeSchwartz, hB, SchwartzMap.prodSMulCLM_apply, Function.comp_def] using
      (L η).continuous.comp ((SchwartzMap.prodSMulCLM (F a)).continuous.comp F.continuous)

/-- There is a neighbourhood of zero in the Lie algebra such that, for every smooth cutoff
supported there, the cutoff star product is jointly continuous and complex bilinear on Schwartz
symbols. The neighbourhood depends only on the Lie group and the model space. -/
theorem exists_mem_nhds_continuous_bilinear_starProduct :
    ∃ U ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ U →
      ∃ B : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ),
        (Continuous fun p : 𝓢(E, ℂ) × 𝓢(E, ℂ) ↦ B p.1 p.2) ∧
        ∀ a b : 𝓢(E, ℂ), (B a b : E → ℂ) = starProduct G χ a b := by
  obtain ⟨Ω, hΩ, h0, hsmooth, hsurj, -⟩ :=
    exists_isOpen_mulInvariantLocalMul (I := 𝓘(ℝ, E)) (G := G)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds h0)
  refine ⟨Metric.closedBall 0 (r / 2), Metric.closedBall_mem_nhds _ (half_pos hr),
    fun {χ} hχ hχU ↦ ?_⟩
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχU
  refine exists_continuous_bilinear_starProduct G hΩ hsmooth hsurj hχ hχc
    ((prod_mono hχU hχU).trans ?_)
  rw [closedBall_prod_same]
  exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball

end TauCeti
