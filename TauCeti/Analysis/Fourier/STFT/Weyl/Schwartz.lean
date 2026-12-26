/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Weyl.Basic
public import TauCeti.Analysis.Fourier.STFT.Symplectic
public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier

/-!
# Schwartz kernels of Weyl operators

For a Schwartz symbol the inverse momentum transform is an ordinary Fourier
integral with positive phase. Evaluating it in midpoint coordinates gives a
Schwartz representative of the L² kernel, acting on arbitrary L² signals.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal

namespace TauCeti.TimeFrequencyAnalysis

open TauCeti.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

open SchwartzMap
local notation "Z" => WithLp 2 (E × E)

/-- On Schwartz symbols the unitary inverse transform in momentum agrees with
the inverse Schwartz automorphism. -/
theorem partialFourierInvSnd_phaseEuclidean_symm_toLp (a : 𝓢(Z, ℂ)) :
    Lp.partialFourierInvSnd (phaseEuclidean.symm (a.toLp 2 volume)) =
      phaseEuclidean.symm ((partialFourierSndCLE.symm a).toLp 2 volume) := by
  obtain ⟨b, rfl⟩ := partialFourierSndCLE.surjective a
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine Lp.partialFourierInvSnd_eq (coeFn_phaseEuclidean_symm_toLp b) ?_ ?_
  · exact ((WithLp.volume_preserving_toLp E E).integrable_comp_of_integrable
      b.integrable).prod_right_ae
  · refine (coeFn_phaseEuclidean_symm_toLp _).trans ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      simp [coe_partialFourierSndCLE, Real.partialFourierSnd_apply]

/-- The Schwartz kernel obtained by inverse Fourier transform in momentum and
pullback to the output and input variables. -/
def weylKernelSchwartz (a : 𝓢(Z, ℂ)) : 𝓢(E × E, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
    (midpointDifferenceEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm)
    (partialFourierSndCLE.symm a)

/-- The midpoint formula, with positive phase and frequency measured in cycles. -/
theorem weylKernelSchwartz_apply (a : 𝓢(Z, ℂ)) (s t : E) :
    weylKernelSchwartz a (s, t) = ∫ p : E, Real.fourierChar ⟪p, s - t⟫_ℝ •
      a (WithLp.toLp 2 ((2 : ℝ)⁻¹ • (s + t), p)) := by
  rw [weylKernelSchwartz, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    partialFourierSndCLE_symm_apply, partialFourierSnd_partialFourierSnd,
    coe_partialFourierSnd, Real.partialFourierSnd_apply]
  simp [-neg_sub, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq]

/-- The Schwartz kernel represents the unitary kernel of the embedded symbol. -/
theorem coeFn_weylKernel_phaseEuclidean_symm_toLp (a : 𝓢(Z, ℂ)) :
    ⇑(weylKernel (phaseEuclidean.symm (a.toLp 2 volume))) =ᵐ[volume] weylKernelSchwartz a := by
  refine (coeFn_weylKernel _).trans ?_
  rw [partialFourierInvSnd_phaseEuclidean_symm_toLp]
  refine ((measurePreserving_midpointDifferenceEquiv volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_phaseEuclidean_symm_toLp _)).trans ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [weylKernelSchwartz, compCLMOfContinuousLinearEquiv_apply]

/-- The midpoint kernel acts by integration on every square-integrable signal. -/
theorem isKernelOperatorL2_weyl_phaseEuclidean_symm_toLp (a : 𝓢(Z, ℂ)) :
    IsKernelOperatorL2 (weyl (phaseEuclidean.symm (a.toLp 2 volume))) (weylKernelSchwartz a) :=
  (isKernelOperatorL2_weyl _).congr_kernel (coeFn_weylKernel_phaseEuclidean_symm_toLp a)

end TauCeti.TimeFrequencyAnalysis
