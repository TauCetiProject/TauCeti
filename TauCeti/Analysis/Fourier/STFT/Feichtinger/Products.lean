/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Representative
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator

/-!
# Products in Feichtinger's algebra

An L¹ kernel acts by integrating translations in the algebra norm. On the continuous
representatives this action is ordinary convolution at every point. Restricting the
action to two Feichtinger signals gives a bounded bilinear product. The Fourier
isometry interchanges it with pointwise multiplication and gives both products
the same bound, the L¹ norm of the unit Gaussian.

See Jakobsen, *On a (no longer) new Segal algebra*, Corollary 4.14, p. 21.
-/

public section

noncomputable section

open MeasureTheory
open scoped FourierTransform Convolution ENNReal

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E
local notation "A" => Lp ℂ 1 (volume : Measure E)
local notation "γ" => SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 1 (volume : Measure E)

private theorem memLp_translate (f : S₀) :
    MemLp (fun x ↦ shift (x, 0) f) ∞ volume :=
  memLp_top_of_bound ((continuous_shift f).comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun _ ↦ (LinearIsometry.norm_map _ _).le)

/-- The weighted translates in the convolution formula are integrable in the algebra norm. -/
theorem integrable_smul_translate (a : A) (f : S₀) :
    Integrable fun x ↦ a x • shift (x, 0) f :=
  (L1.integrable_coeFn a).smul_of_top_left (memLp_translate f)

/-- Convolution with an arbitrary integrable kernel acts continuously on Feichtinger's algebra. -/
def convolutionL1 : A →L[ℂ] S₀ →L[ℂ] S₀ :=
  (LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := fun f : S₀ ↦ representableOperatorMap ℂ ((memLp_translate f).toLp _)
      map_add' := by
        intro f g
        ext a : 1
        simp only [add_apply, representableOperatorMap_toLp, map_add, smul_add,
          integral_add (integrable_smul_translate a f) (integrable_smul_translate a g)]
      map_smul' := by
        intro c f
        ext a : 1
        simp only [RingHom.id_apply, smul_apply, representableOperatorMap_toLp, map_smul,
          smul_comm _ c, integral_smul] }
    1 fun f ↦ by
      rw [one_mul]
      refine (norm_representableOperatorMap_le _).trans
        (Lp.norm_le_of_ae_bound_top (norm_nonneg _) ?_)
      filter_upwards [(memLp_translate f).coeFn_toLp] with x hx
      simp [hx]).flip

/-- Convolution integrates translates in the norm of Feichtinger's algebra. -/
theorem convolutionL1_apply (a : A) (f : S₀) :
    convolutionL1 a f = ∫ x, a x • shift (x, 0) f := by
  rw [convolutionL1, ContinuousLinearMap.flip_apply, LinearMap.mkContinuous_apply]
  exact representableOperatorMap_toLp (memLp_translate f) a

/-- Convolution increases the algebra norm by at most a factor of the kernel's L¹ norm. -/
theorem norm_convolutionL1_le (a : A) (f : S₀) : ‖convolutionL1 a f‖ ≤ ‖a‖ * ‖f‖ := by
  have h : ‖(convolutionL1 (E := E))‖ ≤ 1 := by
    rw [convolutionL1, ContinuousLinearMap.opNorm_flip]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  apply ContinuousLinearMap.le_of_opNorm_le
  simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ h a

/-- On continuous representatives, convolution by an L¹ kernel agrees everywhere with
ordinary convolution. -/
@[simp] theorem coe_repr_convolutionL1 (a : A) (f : S₀) :
    ⇑(repr (convolutionL1 a f)) = ⇑a ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑(repr f) := by
  funext t
  rw [convolutionL1_apply, convolution_def]
  simpa [ContinuousLinearMap.mul_apply', smul_eq_mul] using
    ((ZeroAtInftyContinuousMap.evalCLM ℂ t ∘L repr).integral_comp_comm
      (integrable_smul_translate a f)).symm

/-- Convolution of two members of Feichtinger's algebra. -/
def convolution : S₀ →L[ℂ] S₀ →L[ℂ] S₀ := convolutionL1 ∘L reprL1

theorem convolution_apply (f g : S₀) : convolution f g = convolutionL1 (reprL1 f) g := (rfl)

/-- The continuous representative of a convolution is the convolution of the representatives. -/
@[simp] theorem coe_repr_convolution (f g : S₀) :
    ⇑(repr (convolution f g)) = ⇑(repr f) ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑(repr g) := by
  rw [convolution_apply, coe_repr_convolutionL1]
  exact convolution_congr _ (coeFn_reprL1 f) Filter.EventuallyEq.rfl

/-- The L¹ norm of the unit Gaussian bounds the bilinear norm of convolution. -/
theorem norm_convolution_le (f g : S₀) :
    ‖convolution f g‖ ≤ ‖γ‖ * ‖f‖ * ‖g‖ := by
  rw [convolution_apply]
  exact (norm_convolutionL1_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_reprL1_le f) (norm_nonneg _))

/-- Pointwise multiplication in Feichtinger's algebra, transported from convolution
by the Fourier isometry. -/
def pointwiseMul : S₀ →L[ℂ] S₀ →L[ℂ] S₀ :=
  let F := FourierTransform.fourierCLM ℂ S₀
  let G := FourierTransform.fourierInvCLM ℂ S₀
  ContinuousLinearMap.compL ℂ S₀ S₀ S₀ F ∘L convolution.bilinearComp G G

/-- The Fourier transform takes convolution to pointwise multiplication. -/
@[simp] theorem fourier_convolution (f g : S₀) :
    𝓕 (convolution f g) = pointwiseMul (𝓕 f) (𝓕 g) := by
  simp [pointwiseMul, ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply]

/-- The inverse Fourier transform takes pointwise multiplication to convolution. -/
@[simp] theorem fourierInv_pointwiseMul (f g : S₀) :
    𝓕⁻ (pointwiseMul f g) = convolution (𝓕⁻ f) (𝓕⁻ g) := by
  apply (fourierTransformₗᵢ E).injective
  simp

/-- The continuous representative of a pointwise product is the pointwise product
of the continuous representatives. -/
@[simp] theorem repr_pointwiseMul (f g : S₀) :
    repr (pointwiseMul f g) = repr f * repr g := by
  obtain ⟨f, rfl⟩ := (fourierTransformₗᵢ E).surjective f
  obtain ⟨g, rfl⟩ := (fourierTransformₗᵢ E).surjective g
  apply ZeroAtInftyContinuousMap.ext
  intro t
  rw [fourierTransformₗᵢ_apply, fourierTransformₗᵢ_apply, ← fourier_convolution]
  simp only [mul_apply, coe_repr_fourier, coe_repr_convolution]
  exact Real.fourier_mul_convolution_eq (integrable_repr f) (integrable_repr g) t

/-- The inverse Fourier transform takes convolution to pointwise multiplication. -/
@[simp] theorem fourierInv_convolution (f g : S₀) :
    𝓕⁻ (convolution f g) = pointwiseMul (𝓕⁻ f) (𝓕⁻ g) := by
  apply repr_injective
  apply ZeroAtInftyContinuousMap.ext
  intro t
  simp only [repr_pointwiseMul, mul_apply, coe_repr_fourierInv,
    coe_repr_convolution, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq (integrable_repr f) (integrable_repr g) (-t)

/-- The Fourier transform takes pointwise multiplication to convolution. -/
@[simp] theorem fourier_pointwiseMul (f g : S₀) :
    𝓕 (pointwiseMul f g) = convolution (𝓕 f) (𝓕 g) := by
  apply (fourierTransformₗᵢ E).symm.injective
  simp

/-- Pointwise multiplication has the same Gaussian bound as convolution. -/
theorem norm_pointwiseMul_le (f g : S₀) :
    ‖pointwiseMul f g‖ ≤ ‖γ‖ * ‖f‖ * ‖g‖ := by
  rw [← norm_fourierInv_eq (pointwiseMul f g), fourierInv_pointwiseMul]
  simpa using norm_convolution_le (𝓕⁻ f) (𝓕⁻ g)

theorem pointwiseMul_comm (f g : S₀) : pointwiseMul f g = pointwiseMul g f := by
  apply repr_injective
  simp [mul_comm]

theorem pointwiseMul_assoc (f g h : S₀) :
    pointwiseMul (pointwiseMul f g) h = pointwiseMul f (pointwiseMul g h) := by
  apply repr_injective
  simp [mul_assoc]

theorem convolution_comm (f g : S₀) : convolution f g = convolution g f := by
  apply (fourierTransformₗᵢ E).injective
  simp [pointwiseMul_comm]

theorem convolution_assoc (f g h : S₀) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  apply (fourierTransformₗᵢ E).injective
  simp [pointwiseMul_assoc]

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
