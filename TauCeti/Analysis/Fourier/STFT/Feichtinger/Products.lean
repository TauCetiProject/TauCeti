/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Fourier
public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Representative
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator
import TauCeti.Analysis.Fourier.LpSpace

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

/-- Representatives commute with complex conjugation. -/
@[simp] theorem repr_star (f : S₀) : repr (star f) = star (repr f) := by
  apply DFunLike.coe_injective
  apply repr_eq_of_ae_eq _ (map_continuous _)
  rw [toL2_star, ZeroAtInftyContinuousMap.coe_star]
  exact (Lp.coeFn_star f.toL2).trans (coeFn_toL2 f).star

/-- Parity reflects the continuous representative across the origin. -/
@[simp] theorem repr_parity_apply (f : S₀) (t : E) : repr (parity f) t = repr f (-t) := by
  refine congrFun (repr_eq_of_ae_eq (parity f) (u := fun x ↦ repr f (-x))
    ((repr f).continuous.comp continuous_neg) ?_) t
  exact (coeFn_toL2_parity f).trans
    ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (coeFn_toL2 f))

/-- On continuous representatives the Fourier isometry is the Fourier integral. -/
@[simp] theorem coe_repr_fourier (f : S₀) : ⇑(repr (fourier f)) = 𝓕 (⇑(repr f)) := by
  apply repr_eq_of_ae_eq _ (integrable_repr f).continuous_fourier
  have hm := (Lp.memLp f.toL2).ae_eq (coeFn_toL2 f)
  rw [toL2_fourier, Lp.ext ((coeFn_toL2 f).trans hm.coeFn_toLp.symm)]
  exact (integrable_repr f).coeFn_fourier_toLp hm

/-- The inverse Fourier isometry agrees with the inverse Fourier integral on representatives. -/
@[simp] theorem coe_repr_fourier_symm (f : S₀) : ⇑(repr (fourier.symm f)) = 𝓕⁻ (⇑(repr f)) := by
  obtain ⟨f, rfl⟩ := fourier.surjective f
  rw [fourier.symm_apply_apply, coe_repr_fourier]
  have hc : Continuous ⇑(repr f) := (repr f).continuous
  exact (hc.fourierInv_fourier_eq (integrable_repr f)
    (by rw [← coe_repr_fourier]; exact integrable_repr _)).symm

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
  let F := (fourier (E := E)).toLinearIsometry.toContinuousLinearMap
  let G := (fourier (E := E)).symm.toLinearIsometry.toContinuousLinearMap
  ContinuousLinearMap.compL ℂ S₀ S₀ S₀ F ∘L convolution.bilinearComp G G

/-- The Fourier transform takes convolution to pointwise multiplication. -/
@[simp] theorem fourier_convolution (f g : S₀) :
    fourier (convolution f g) = pointwiseMul (fourier f) (fourier g) := by
  simp [pointwiseMul, ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply]

/-- The inverse Fourier transform takes pointwise multiplication to convolution. -/
@[simp] theorem fourier_symm_pointwiseMul (f g : S₀) :
    fourier.symm (pointwiseMul f g) = convolution (fourier.symm f) (fourier.symm g) := by
  apply fourier.injective
  simp

/-- The continuous representative of a pointwise product is the pointwise product
of the continuous representatives. -/
@[simp] theorem repr_pointwiseMul (f g : S₀) :
    repr (pointwiseMul f g) = repr f * repr g := by
  obtain ⟨f, rfl⟩ := fourier.surjective f
  obtain ⟨g, rfl⟩ := fourier.surjective g
  apply ZeroAtInftyContinuousMap.ext
  intro t
  rw [← fourier_convolution]
  simp only [mul_apply, coe_repr_fourier, coe_repr_convolution]
  exact Real.fourier_mul_convolution_eq (integrable_repr f) (integrable_repr g) t

/-- The inverse Fourier transform takes convolution to pointwise multiplication. -/
@[simp] theorem fourier_symm_convolution (f g : S₀) :
    fourier.symm (convolution f g) = pointwiseMul (fourier.symm f) (fourier.symm g) := by
  apply repr_injective
  apply ZeroAtInftyContinuousMap.ext
  intro t
  simp only [repr_pointwiseMul, mul_apply, coe_repr_fourier_symm,
    coe_repr_convolution, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq (integrable_repr f) (integrable_repr g) (-t)

/-- The Fourier transform takes pointwise multiplication to convolution. -/
@[simp] theorem fourier_pointwiseMul (f g : S₀) :
    fourier (pointwiseMul f g) = convolution (fourier f) (fourier g) := by
  apply fourier.symm.injective
  simp

/-- Pointwise multiplication has the same Gaussian bound as convolution. -/
theorem norm_pointwiseMul_le (f g : S₀) :
    ‖pointwiseMul f g‖ ≤ ‖γ‖ * ‖f‖ * ‖g‖ := by
  rw [← fourier.symm.norm_map (pointwiseMul f g), fourier_symm_pointwiseMul]
  simpa using norm_convolution_le (fourier.symm f) (fourier.symm g)

theorem pointwiseMul_comm (f g : S₀) : pointwiseMul f g = pointwiseMul g f := by
  apply repr_injective
  simp [mul_comm]

theorem pointwiseMul_assoc (f g h : S₀) :
    pointwiseMul (pointwiseMul f g) h = pointwiseMul f (pointwiseMul g h) := by
  apply repr_injective
  simp [mul_assoc]

theorem convolution_comm (f g : S₀) : convolution f g = convolution g f := by
  apply fourier.injective
  simp [pointwiseMul_comm]

theorem convolution_assoc (f g h : S₀) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  apply fourier.injective
  simp [pointwiseMul_assoc]

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
