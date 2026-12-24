/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Schwartz functions in the realised homogeneous Sobolev spaces `\dot W^{s,∞}`

Let `E` be a nontrivial real inner product space of finite dimension `n`, and let `s > -n`. For a
Schwartz function `f` on `E` the function `(2π‖ξ‖)^s 𝓕 f ξ` is integrable: its only singularity is
at the origin, where `‖ξ‖^s` is integrable. So its inverse Fourier transform is a bounded uniformly
continuous function `|D|^s f`, the Riesz derivative `SchwartzMap.rieszDeriv f s`. We show that `f`
is an element of the realised homogeneous Sobolev space `\dot W^{s,∞}`
(`TauCeti.HomogeneousSobolevSpace F φ s ∞`) with this Riesz derivative.

The point that needs an argument is that `|D|^s f` vanishes at low frequencies. This holds for the
inverse Fourier transform of every integrable function
(`TemperedDistribution.toTemperedDistribution_mem_vanishingAtLowFrequencies_of_ae_eq_fourierInv`).
For bounded functions in general it fails, as the constants show.

On `ℝ⁴` the range of orders contains `-2 < s < 0`, for which the spaces `\dot W^{s,∞}` appear in
the study of the Yang–Mills heat flow.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.ofSchwartz`: the linear map `𝓢(E, F) → \dot W^{s,∞}`, `s > -n`,
  that sends a Schwartz function to itself, as a distribution
  (`TauCeti.HomogeneousSobolevSpace.toDistr_ofSchwartz`).
* `TauCeti.HomogeneousSobolevSpace.coeFn_rieszDeriv_ofSchwartz`: the Riesz derivative of
  `ofSchwartz φ hs f` is `SchwartzMap.rieszDeriv f s` almost everywhere.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Module
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousSobolevSpace

open TemperedDistribution

variable {s : ℝ}

/-- The blocks of the Riesz derivative of a Schwartz function `f` are the Riesz derivatives of the
blocks of `f`: both pair with `η` as `∫ (2π‖ξ‖)^s ψⱼ (𝓕⁻ η) • 𝓕 f`. -/
private theorem homogeneousLittlewoodPaleyBlock_eq_rieszDerivBlock_of_ae_eq_rieszDeriv
    (φ : ContDiffBump (0 : E)) (hs : -(finrank ℝ E : ℝ) < s) (f : 𝓢(E, F))
    {g : Lp F ∞ (volume : Measure E)} (hg : g =ᵐ[volume] f.rieszDeriv s) (j : ℤ) :
    homogeneousLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) =
      rieszDerivBlock F φ s j (f.toTemperedDistributionCLM E F volume) := by
  rw [funext (f.rieszDeriv_apply s)] at hg
  ext η
  rw [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv
      (f.integrable_rieszDeriv_symbol_smul_fourier hs) hg
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, fourierMultiplierCLM_apply,
    fourier_toTemperedDistributionCLM_eq, fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans
    (SchwartzMap.toTemperedDistributionCLM_apply_apply volume (𝓕 f) _).symm
  rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]
  simp only [φ.coe_littlewoodPaleyPiece, ← Complex.coe_smul, smul_smul, smul_eq_mul]
  congr 1
  ring

variable [Nontrivial E]

/-- **Schwartz functions lie in `\dot W^{s,∞}` for `s > -n`**, where `n ≥ 1` is the dimension of
`E`: the linear map that sends a Schwartz function `f` to itself, as an element of `\dot W^{s,∞}`.
Its Riesz derivative of order `s` is `SchwartzMap.rieszDeriv f s = 𝓕⁻ ((2π‖ξ‖)^s 𝓕 f)`
(`TauCeti.HomogeneousSobolevSpace.coeFn_rieszDeriv_ofSchwartz`), which is uniformly continuous
(`SchwartzMap.uniformContinuous_rieszDeriv`). -/
def ofSchwartz (φ : ContDiffBump (0 : E)) (hs : -(finrank ℝ E : ℝ) < s) :
    𝓢(E, F) →ₗ[ℂ] HomogeneousSobolevSpace F φ s ∞ where
  toFun f :=
    { toDistr := f.toTemperedDistributionCLM E F volume
      mem_vanishingAtLowFrequencies_toDistr := by
        rw [← Lp.toTemperedDistribution_toLp_eq (p := 1), mem_vanishingAtLowFrequencies_iff]
        exact tendsto_fourierMultiplierCLM_two_zpow_atBot φ ENNReal.one_ne_top _
      rieszDeriv := (f.memLp_top_rieszDeriv s).toLp _
      mem_vanishingAtLowFrequencies_rieszDeriv :=
        toTemperedDistribution_mem_vanishingAtLowFrequencies_of_ae_eq_fourierInv φ
          (f.integrable_rieszDeriv_symbol_smul_fourier hs)
          ((MemLp.coeFn_toLp _).trans (.of_eq (funext (f.rieszDeriv_apply s))))
      homogeneousLittlewoodPaleyBlock_rieszDeriv :=
        homogeneousLittlewoodPaleyBlock_eq_rieszDerivBlock_of_ae_eq_rieszDeriv φ hs f
          (MemLp.coeFn_toLp _) }
  map_add' f g := ext (map_add (SchwartzMap.toTemperedDistributionCLM E F volume) f g)
  map_smul' c f := ext (map_smul (SchwartzMap.toTemperedDistributionCLM E F volume) c f)

/-- The distribution of `ofSchwartz φ hs f` is that of the Schwartz function `f`. -/
@[simp]
theorem toDistr_ofSchwartz (φ : ContDiffBump (0 : E)) (hs : -(finrank ℝ E : ℝ) < s) (f : 𝓢(E, F)) :
    (ofSchwartz φ hs f).toDistr = f.toTemperedDistributionCLM E F volume := (rfl)

/-- The Riesz derivative of `ofSchwartz φ hs f` agrees almost everywhere with the Riesz derivative
`SchwartzMap.rieszDeriv f s` of the Schwartz function `f`. -/
theorem coeFn_rieszDeriv_ofSchwartz (φ : ContDiffBump (0 : E)) (hs : -(finrank ℝ E : ℝ) < s)
    (f : 𝓢(E, F)) : (ofSchwartz φ hs f).rieszDeriv =ᵐ[volume] f.rieszDeriv s :=
  (f.memLp_top_rieszDeriv s).coeFn_toLp

end TauCeti.HomogeneousSobolevSpace
