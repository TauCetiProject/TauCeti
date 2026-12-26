/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The weighted Fourier realization of a Bessel potential space

The Fourier transform identifies the Hilbert space `H^s(E, F)` with the whole of
`L²((1 + ‖ξ‖²)^s dξ, F)`. Putting the weight into the measure makes this realization
compatible with Fubini's isometry for product measures, for example when treating
space-time Fourier transforms as transforms in time with values in a spatial Hilbert space.

We combine `BesselPotentialSpace.toLpₗᵢ`, Plancherel's isometry and
`TauCeti.weightL2Isometry`. The representative is `BesselPotentialSpace.fourierFun`.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped BesselPotentialSpace FourierTransform

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {s : ℝ}

variable (E F s) in
/-- The Fourier transform as a linear isometric equivalence onto weighted `L²`. -/
def fourierFunₗᵢ : H^{s}(E, F) ≃ₗᵢ[ℂ]
    Lp F 2 (volume.withDensity fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)) :=
  ((toLpₗᵢ E F s 2).trans (Lp.fourierTransformₗᵢ E F)).trans
    (weightL2Isometry ℂ volume (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s)
      (.of_forall fun _ ↦ by positivity) (by fun_prop)).symm

/-- The representative of the isometry is the Fourier transform, Lebesgue almost everywhere. -/
theorem coeFn_fourierFunₗᵢ (u : H^{s}(E, F)) :
    fourierFunₗᵢ E F s u =ᵐ[volume] u.fourierFun := by
  rw [fourierFunₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    toLpₗᵢ_apply, Lp.fourierTransformₗᵢ_apply]
  refine (coeFn_weightL2Isometry_symm ℂ volume (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s)
    (.of_forall fun _ ↦ by positivity) (by fun_prop) (𝓕 u.toLp)).trans ?_
  refine .of_forall fun ξ ↦ ?_
  dsimp only
  rw [fourierFun_apply, Complex.coe_smul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  ring_nf

/-- Every weighted square-integrable function is the transform of its inverse image,
Lebesgue almost everywhere. -/
theorem fourierFun_fourierFunₗᵢ_symm (g : Lp F 2
    (volume.withDensity fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s))) :
    ((fourierFunₗᵢ E F s).symm g).fourierFun =ᵐ[volume] g := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (coeFn_fourierFunₗᵢ ((fourierFunₗᵢ E F s).symm g)).symm

/-- Above the Sobolev embedding threshold the Fourier transform is absolutely integrable. -/
theorem integrable_fourierFun (hs : Module.finrank ℝ E < 2 * s) (u : H^{s}(E, F)) :
    Integrable u.fourierFun := by
  rw [← integrable_norm_iff u.aestronglyMeasurable_fourierFun]
  simp_rw [u.norm_fourierFun]
  exact (memLp_rpow_neg_one_add_norm_sq volume hs).integrable_mul (Lp.memLp (𝓕 u.toLp)).norm

/-- The continuous representative above the embedding threshold is given everywhere by the
inverse Fourier integral of the weighted-space representative. -/
theorem toZeroAtInfty_eq_fourierInv_fourierFun (hs : Module.finrank ℝ E < 2 * s)
    (u : H^{s}(E, F)) : ⇑(toZeroAtInfty hs u) = 𝓕⁻ u.fourierFun := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have h₁ := integrable_fourierFun hs u
  have h₂ := (Lp.memLp _).ae_eq (coeFn_fourier_inclusionLp h0 u)
  refine (Continuous.ae_eq_iff_eq volume (toZeroAtInfty hs u).continuous
    h₁.continuous_fourierInv).mp ?_
  refine (coeFn_inclusionLp_ae_eq_toZeroAtInfty h0 u).symm.trans ?_
  have heq : h₂.toLp _ = 𝓕 (inclusionLp h0 u) :=
    Lp.ext (h₂.coeFn_toLp.trans (coeFn_fourier_inclusionLp h0 u).symm)
  simpa only [heq, FourierTransform.fourierInv_fourier_eq] using h₁.coeFn_fourierInv_toLp h₂

end BesselPotentialSpace
