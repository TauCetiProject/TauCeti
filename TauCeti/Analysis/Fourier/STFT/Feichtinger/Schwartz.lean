/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Fourier
public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Representative
public import TauCeti.Analysis.Fourier.STFT.Schwartz
import TauCeti.Analysis.Fourier.STFT.Feichtinger.Synthesis
import TauCeti.Analysis.Fourier.FourierCharDeriv

/-!
# Schwartz functions in Feichtinger's algebra

The continuous inclusion of Schwartz space into Feichtinger's algebra intertwines
time-frequency shifts. We use the uncentered shift `M_ω T_x`, multiplying the translate
by the plane wave `t ↦ exp(2πi⟪t, ω⟫)`. The range contains the shift orbit of the unit
Gaussian and is therefore dense in the Feichtinger norm. See Faulhuber, *Time-Frequency
Analysis*, Proposition 8.16, p. 112, with `p = q = 1` (arXiv:2204.01596).
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped FourierTransform InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E
local notation "γ" => TimeFrequencyAnalysis.unitGaussian E

/-- The continuous inclusion of Schwartz functions into Feichtinger's algebra. -/
def ofSchwartz : 𝓢(E, ℂ) →L[ℂ] S₀ where
  toFun f := ⟨f.toLp 2 volume, (mem_feichtingerSubmodule_iff _).2 (integrable_stft_toLp γ f)⟩
  map_add' f g := by
    apply toL2_injective
    rw [toL2_add]
    simpa only [toLpCLM_apply] using map_add (toLpCLM ℂ ℂ 2 volume) f g
  map_smul' c f := by
    apply toL2_injective
    rw [toL2_smul, RingHom.id_apply]
    simpa only [toLpCLM_apply] using map_smul (toLpCLM ℂ ℂ 2 volume) c f
  cont := by
    apply isometry_toL1.isUniformInducing.isInducing.continuous_iff.mpr
    refine ((Lp.isometry_compMeasurePreserving (WithLp.volume_preserving_toLp E E)).continuous.comp
      (continuous_toLp.comp (continuous_stftSchwartz γ))).congr fun f ↦ ?_
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    refine ((WithLp.volume_preserving_toLp E E).quasiMeasurePreserving.ae_eq_comp
      ((stftSchwartz γ f).coeFn_toLp one_ne_zero)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (coeFn_toL1 _).symm
    exact Filter.Eventually.of_forall fun z ↦ stftSchwartz_apply γ f z.1 z.2

@[simp] theorem toL2_ofSchwartz (f : 𝓢(E, ℂ)) : (ofSchwartz f).toL2 = f.toLp 2 volume :=
  (rfl)

/-- Distinct Schwartz functions determine distinct elements of Feichtinger's algebra. -/
theorem ofSchwartz_injective : Function.Injective (ofSchwartz (E := E)) := by
  intro f g h
  exact injective_toLp two_ne_zero volume (by simpa using congrArg toL2 h)

@[simp] theorem ofSchwartz_unitGaussian : ofSchwartz γ = unitGaussian E := by
  apply toL2_injective
  simp

@[simp] theorem repr_ofSchwartz (f : 𝓢(E, ℂ)) :
    repr (ofSchwartz f) = f.toZeroAtInfty := by
  apply DFunLike.coe_injective
  rw [funext f.toZeroAtInfty_apply]
  refine repr_eq_of_ae_eq _ f.continuous ?_
  rw [toL2_ofSchwartz]
  exact f.coeFn_toLp two_ne_zero

@[simp] theorem reprL1_ofSchwartz (f : 𝓢(E, ℂ)) :
    reprL1 (ofSchwartz f) = f.toLp 1 volume := by
  apply Lp.ext
  refine (coeFn_reprL1 _).trans ?_
  rw [repr_ofSchwartz, funext f.toZeroAtInfty_apply]
  exact (f.coeFn_toLp one_ne_zero).symm

/-- The Feichtinger Fourier isometry extends the Schwartz Fourier transform. -/
@[simp] theorem fourier_ofSchwartz (f : 𝓢(E, ℂ)) :
    fourier (ofSchwartz f) = ofSchwartz (𝓕 f) := by
  apply toL2_injective
  rw [toL2_fourier, toL2_ofSchwartz, toL2_ofSchwartz, SchwartzMap.toLp_fourier_eq]

/-- The inverse Fourier isometry extends the inverse Schwartz Fourier transform. -/
@[simp] theorem fourier_symm_ofSchwartz (f : 𝓢(E, ℂ)) :
    fourier.symm (ofSchwartz f) = ofSchwartz (𝓕⁻ f) := by
  apply toL2_injective
  rw [toL2_fourier_symm, toL2_ofSchwartz, toL2_ofSchwartz, SchwartzMap.toLp_fourierInv_eq]

/-- On Schwartz functions a shift acts by translation followed by modulation. -/
theorem shift_ofSchwartz (z : E × E) (f : 𝓢(E, ℂ)) :
    shift z (ofSchwartz f) =
      ofSchwartz (smulLeftCLM ℂ (fun t ↦ (Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ))
        (compSubConstCLM ℂ z.1 f)) := by
  apply repr_injective
  ext t
  simp [smulLeftCLM_apply_apply (Real.hasTemperateGrowth_fourierChar_inner _)]

/-- Schwartz functions are dense in the Feichtinger norm. -/
theorem denseRange_ofSchwartz : DenseRange (ofSchwartz (E := E)) := by
  refine Dense.mono ?_ (dense_span_range_shift (unitGaussian E) (unitGaussian_ne_zero E))
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, SetLike.coe_subset_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  rw [← ofSchwartz_unitGaussian]
  exact ⟨_, (shift_ofSchwartz z γ).symm⟩

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
