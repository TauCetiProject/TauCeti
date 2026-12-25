/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.PhaseSpace
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Geometry.Symplectic.Standard.L2
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The symplectic Fourier transform

The kernel is the negative Fourier character of `σ(z,w) = ω·y − x·η`, with the
output variable first. This is the transform in Faulhuber, *Time-Frequency Analysis*,
Definition 7.11 and Proposition 7.12, pp. 78–79, with the sign of the form and the
order of its arguments both reversed. A quarter turn of the ordinary Fourier transform
gives an involution on Schwartz space and on L².
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E]

local notation "K" => Lp ℂ 2 (volume : Measure (E × E))
local notation "Z" => WithLp 2 (E × E)
open SchwartzMap

section Rotation

variable [NormedSpace ℝ E]

/-- The phase-space quarter turn sending position and frequency to frequency and
negative position. Its inner product with the integration variable is the symplectic form. -/
def phaseRotation : Z ≃ₗᵢ[ℝ] Z where
  toLinearEquiv := (AlmostComplexStructure.productL2 E).linearEquiv.symm
  norm_map' z := by simp [WithLp.prod_norm_eq_of_L2, add_comm]

/-- The time-frequency quarter turn is the inverse of the standard complex structure. -/
theorem phaseRotation_eq_neg_productL2 (z : Z) :
    phaseRotation z = -AlmostComplexStructure.productL2 E z :=
  (AlmostComplexStructure.productL2 E).linearEquiv_symm_apply z

theorem phaseRotation_apply (z : Z) :
    phaseRotation z = WithLp.toLp 2 (z.snd, -z.fst) := by
  simp [phaseRotation_eq_neg_productL2, WithLp.ext_iff]

@[simp] theorem phaseRotation_phaseRotation (z : Z) :
    phaseRotation (phaseRotation z) = -z := by
  simp only [phaseRotation_eq_neg_productL2, map_neg, AlmostComplexStructure.apply_apply, neg_neg]

end Rotation

variable [InnerProductSpace ℝ E]

theorem inner_phaseRotation (z w : E × E) :
    ⟪WithLp.toLp 2 w, phaseRotation (WithLp.toLp 2 z)⟫_ℝ = sigma z w := by
  rw [← stdSymplecticFormL2_apply_productL2, phaseRotation_eq_neg_productL2, map_neg,
    AlmostComplexStructure.apply_apply, neg_neg]
  rw [sigma_anticomm w z, sigma_apply, neg_sub]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Symplectic Fourier integral on phase space, with Lebesgue product measure. -/
def symplecticFourierIntegral (a : E × E → ℂ) (z : E × E) : ℂ :=
  ∫ w, a w * (Real.fourierChar (-sigma z w) : ℂ)

theorem symplecticFourierIntegral_apply (a : E × E → ℂ) (z : E × E) :
    symplecticFourierIntegral a z = ∫ w, a w * (Real.fourierChar (-sigma z w) : ℂ) := (rfl)

/-- Rotation of the frequency argument gives the symplectic Fourier integral. -/
theorem symplecticFourierIntegral_eq_fourier (a : E × E → ℂ) (z : E × E) :
    symplecticFourierIntegral a z = 𝓕 (a ∘ WithLp.ofLp : Z → ℂ)
      (phaseRotation (WithLp.toLp 2 z)) := by
  rw [Real.fourier_eq, ← (WithLp.volume_preserving_toLp E E).integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toHomeomorph.measurableEmbedding]
  simp only [symplecticFourierIntegral_apply, inner_phaseRotation, Circle.smul_def,
    smul_eq_mul, Function.comp_apply, mul_comm]

/-- Translation by `u` gives the symplectic multiplier with negative sign. -/
theorem symplecticFourierIntegral_comp_sub_const (a : E × E → ℂ) (u z : E × E) :
    symplecticFourierIntegral (fun w ↦ a (w - u)) z =
      (Real.fourierChar (-sigma z u) : ℂ) * symplecticFourierIntegral a z := by
  rw [symplecticFourierIntegral_eq_fourier, symplecticFourierIntegral_eq_fourier]
  simpa only [Function.comp_def, inner_phaseRotation, Circle.smul_def, smul_eq_mul,
    WithLp.ofLp_sub, WithLp.ofLp_toLp] using
    fourier_comp_sub_const (a ∘ WithLp.ofLp : Z → ℂ) (WithLp.toLp 2 u)
      (phaseRotation (WithLp.toLp 2 z))

private def rotatedFourier : 𝓢(Z, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  (compCLMOfContinuousLinearEquiv ℂ phaseRotation.toContinuousLinearEquiv).comp
    (FourierTransform.fourierCLM ℂ _)

private theorem rotatedFourier_involutive :
    Function.Involutive (rotatedFourier (E := E)) := by
  intro a
  ext1 z
  simp only [rotatedFourier, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    fourier_compCLMOfContinuousLinearEquiv_apply, phaseRotation_phaseRotation,
    fourier_fourier_apply, neg_neg]

/-- The involutive continuous linear automorphism of Schwartz space. -/
def symplecticFourierSchwartz : 𝓢(Z, ℂ) ≃L[ℂ] 𝓢(Z, ℂ) where
  toLinearEquiv := LinearEquiv.ofInvolutive rotatedFourier.toLinearMap rotatedFourier_involutive
  continuous_toFun := rotatedFourier.continuous
  continuous_invFun := rotatedFourier.continuous

theorem symplecticFourierSchwartz_apply (a : 𝓢(Z, ℂ)) (z : Z) :
    symplecticFourierSchwartz a z = 𝓕 a (phaseRotation z) := by
  simp [symplecticFourierSchwartz, rotatedFourier, compCLMOfContinuousLinearEquiv_apply]

/-- On Schwartz functions the symplectic integral agrees everywhere with the automorphism. -/
theorem symplecticFourierSchwartz_eq_integral (a : 𝓢(Z, ℂ)) (z : E × E) :
    symplecticFourierSchwartz a (WithLp.toLp 2 z) =
      symplecticFourierIntegral (a ∘ WithLp.toLp 2) z := by
  rw [symplecticFourierSchwartz_apply, symplecticFourierIntegral_eq_fourier, fourier_coe]
  simp only [Function.comp_def, WithLp.toLp_ofLp]

@[simp] theorem symplecticFourierSchwartz_symplecticFourierSchwartz (a : 𝓢(Z, ℂ)) :
    symplecticFourierSchwartz (symplecticFourierSchwartz a) = a :=
  rotatedFourier_involutive a

/-- The symplectic Fourier transform on Schwartz space is its own inverse. -/
@[simp] theorem symplecticFourierSchwartz_symm :
    (symplecticFourierSchwartz (E := E)).symm = symplecticFourierSchwartz := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [ContinuousLinearEquiv.symm_apply_eq, symplecticFourierSchwartz_symplecticFourierSchwartz]

/-- Change from product L² to the isometric Euclidean model for Fourier analysis. -/
def phaseEuclidean : K ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Z) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (WithLp.volume_preserving_ofLp E E)
    (WithLp.volume_preserving_toLp E E) (Filter.Eventually.of_forall (WithLp.ofLp_toLp 2))

theorem coeFn_phaseEuclidean (a : K) : ⇑(phaseEuclidean a) =ᵐ[volume] ⇑a ∘ WithLp.ofLp :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (WithLp.volume_preserving_ofLp E E)
    (WithLp.volume_preserving_toLp E E) (Filter.Eventually.of_forall (WithLp.ofLp_toLp 2)) a

theorem coeFn_phaseEuclidean_symm (a : Lp ℂ 2 (volume : Measure Z)) :
    ⇑(phaseEuclidean.symm a) =ᵐ[volume] ⇑a ∘ WithLp.toLp 2 :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (WithLp.volume_preserving_ofLp E E)
    (WithLp.volume_preserving_toLp E E) (Filter.Eventually.of_forall (WithLp.ofLp_toLp 2)) a

/-- The Schwartz embedding in product L² evaluates by the phase-space identification. -/
theorem coeFn_phaseEuclidean_symm_toLp (a : 𝓢(Z, ℂ)) :
    ⇑(phaseEuclidean.symm (a.toLp 2 volume)) =ᵐ[volume] ⇑a ∘ WithLp.toLp 2 := by
  refine (coeFn_phaseEuclidean_symm _).trans ?_
  have ha := a.coeFn_toLp two_ne_zero volume
  exact (WithLp.volume_preserving_toLp E E).quasiMeasurePreserving.ae_eq_comp ha

/-- The unitary symplectic Fourier transform on product L². -/
def symplecticFourier : K ≃ₗᵢ[ℂ] K :=
  let pull := Lp.compMeasurePreservingₗᵢEquiv ℂ phaseRotation.measurePreserving
    phaseRotation.symm.measurePreserving
    (Filter.Eventually.of_forall phaseRotation.apply_symm_apply)
  phaseEuclidean.trans ((Lp.fourierTransformₗᵢ Z ℂ).trans (pull.trans phaseEuclidean.symm))

/-- In Euclidean coordinates the output is the pullback of the L² Fourier transform. -/
theorem coeFn_symplecticFourier_eq_fourier (a : K) :
    ⇑(symplecticFourier a) =ᵐ[volume] fun z ↦
      (𝓕 (phaseEuclidean a)) (phaseRotation (WithLp.toLp 2 z)) := by
  rw [symplecticFourier, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Lp.fourierTransformₗᵢ_apply, LinearIsometryEquiv.trans_apply]
  refine (coeFn_phaseEuclidean_symm _).trans ?_
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ phaseRotation.measurePreserving
    phaseRotation.symm.measurePreserving
    (Filter.Eventually.of_forall phaseRotation.apply_symm_apply) (𝓕 (phaseEuclidean a))
  filter_upwards [(WithLp.volume_preserving_toLp E E).quasiMeasurePreserving.ae_eq_comp h]
    with z hz
  simp only [Function.comp_apply] at hz ⊢
  exact hz

/-- On L¹ ∩ L² the unitary agrees almost everywhere with the integral. -/
theorem coeFn_symplecticFourier (a : K) (ha : Integrable (⇑a)) :
    ⇑(symplecticFourier a) =ᵐ[volume] symplecticFourierIntegral a := by
  have hm := (Lp.memLp a).comp_measurePreserving (WithLp.volume_preserving_ofLp E E)
  have he : phaseEuclidean a = hm.toLp _ :=
    Lp.ext ((coeFn_phaseEuclidean a).trans hm.coeFn_toLp.symm)
  have hi := ((WithLp.volume_preserving_ofLp E E).integrable_comp
    ha.aestronglyMeasurable).mpr ha
  have hf := hi.coeFn_fourier_toLp hm
  refine (coeFn_symplecticFourier_eq_fourier a).trans ?_
  rw [he]
  filter_upwards [(phaseRotation.measurePreserving.comp
    (WithLp.volume_preserving_toLp E E)).quasiMeasurePreserving.ae_eq_comp hf] with z hz
  rw [symplecticFourierIntegral_eq_fourier]
  simp only [Function.comp_apply] at hz
  exact hz

/-- The Schwartz automorphism induces the L² operator on the embedded dense subspace. -/
theorem symplecticFourier_phaseEuclidean_symm_toLp (a : 𝓢(Z, ℂ)) :
    symplecticFourier (phaseEuclidean.symm (a.toLp 2 volume)) =
      phaseEuclidean.symm ((symplecticFourierSchwartz a).toLp 2 volume) := by
  apply Lp.ext
  refine (coeFn_symplecticFourier_eq_fourier _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply, toLp_fourier_eq]
  refine Filter.EventuallyEq.trans ?_ (coeFn_phaseEuclidean_symm_toLp _).symm
  have ha := (𝓕 a).coeFn_toLp two_ne_zero volume
  filter_upwards [(phaseRotation.measurePreserving.comp
    (WithLp.volume_preserving_toLp E E)).quasiMeasurePreserving.ae_eq_comp ha] with z hz
  simp only [Function.comp_apply, symplecticFourierSchwartz_apply] at hz ⊢
  exact hz

/-- Symplectic Fourier inversion on all of phase-space L². -/
@[simp] theorem symplecticFourier_symplecticFourier (a : K) :
    symplecticFourier (symplecticFourier a) = a := by
  obtain ⟨b, rfl⟩ := phaseEuclidean.symm.surjective a
  have hd : DenseRange (toLpCLM ℝ ℂ 2 (volume : Measure Z)) :=
    denseRange_toLpCLM (by simp)
  refine hd.induction_on b (isClosed_eq ?_ ?_) fun φ ↦ ?_
  · exact symplecticFourier.continuous.comp
      (symplecticFourier.continuous.comp phaseEuclidean.symm.continuous)
  · exact phaseEuclidean.symm.continuous
  · simp only [toLpCLM_apply, symplecticFourier_phaseEuclidean_symm_toLp,
      symplecticFourierSchwartz_symplecticFourierSchwartz]

/-- The symplectic Fourier transform on phase-space L² is its own inverse. -/
@[simp] theorem symplecticFourier_symm :
    (symplecticFourier (E := E)).symm = symplecticFourier := by
  ext1 a
  rw [LinearIsometryEquiv.symm_apply_eq, symplecticFourier_symplecticFourier]

end TauCeti.TimeFrequencyAnalysis
