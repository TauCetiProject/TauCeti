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
import TauCeti.Analysis.Fourier.Continuous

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
(`TemperedDistribution.toTemperedDistribution_mem_vanishingAtLowFrequencies_of_fourierInv`). For
bounded functions in general it fails, as the constants show.

On `ℝ⁴` the range of orders contains `-2 < s < 0`, for which the spaces `\dot W^{s,∞}` appear in
the study of the Yang–Mills heat flow.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_toTemperedDistributionCLM`: Schwartz functions
  as elements of `\dot W^{s,∞}`, `s > -n`, with Riesz derivative `SchwartzMap.rieszDeriv f s`.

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

/-- **Schwartz functions lie in `\dot W^{s,∞}` for `s > -n`**, where `n ≥ 1` is the dimension of
`E`. The Riesz derivative of order `s` of a Schwartz function `f` is the function
`SchwartzMap.rieszDeriv f s = 𝓕⁻ ((2π‖ξ‖)^s 𝓕 f)`, which is uniformly continuous
(`SchwartzMap.uniformContinuous_rieszDeriv`). -/
theorem exists_toDistr_eq_toTemperedDistributionCLM [Nontrivial E] (φ : ContDiffBump (0 : E))
    {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) (f : 𝓢(E, F)) :
    ∃ u : HomogeneousSobolevSpace F φ s ∞, u.toDistr = f.toTemperedDistributionCLM E F volume ∧
      u.rieszDeriv =ᵐ[volume] f.rieszDeriv s := by
  set h : E → F := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : 𝓢(E, F)) ξ
  have hh : Integrable h := f.integrable_rieszDeriv_symbol_smul_fourier hs
  have hfh : f.rieszDeriv s = 𝓕⁻ h := funext (f.rieszDeriv_apply s)
  have hbdd (x : E) : ‖𝓕⁻ h x‖ ≤ ∫ ξ, ‖h ξ‖ := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm h _
  have hmem : MemLp (𝓕⁻ h) ∞ (volume : Measure E) :=
    memLp_top_of_bound hh.continuous_fourierInv.aestronglyMeasurable _ (ae_of_all _ hbdd)
  have hf : f.toTemperedDistributionCLM E F volume ∈ vanishingAtLowFrequencies F φ := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 1), mem_vanishingAtLowFrequencies_iff]
    exact tendsto_fourierMultiplierCLM_two_zpow_atBot φ ENNReal.one_ne_top _
  refine ⟨⟨f.toTemperedDistributionCLM E F volume, hf, hmem.toLp _,
    toTemperedDistribution_mem_vanishingAtLowFrequencies_of_fourierInv φ hh hmem.coeFn_toLp,
    fun j ↦ ?_⟩, rfl, by rw [hfh]; exact hmem.coeFn_toLp⟩
  -- Both sides pair with `η` as `∫ (2π‖ξ‖)^s ψⱼ (𝓕⁻ η) • 𝓕 f`.
  ext η
  rw [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv hh hmem.coeFn_toLp
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, fourierMultiplierCLM_apply,
    fourier_toTemperedDistributionCLM_eq, fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans
    (SchwartzMap.toTemperedDistributionCLM_apply_apply volume (𝓕 f) _).symm
  rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]
  simp only [h, φ.coe_littlewoodPaleyPiece, ← Complex.coe_smul, smul_smul, smul_eq_mul]
  congr 1
  ring

end TauCeti.HomogeneousSobolevSpace
