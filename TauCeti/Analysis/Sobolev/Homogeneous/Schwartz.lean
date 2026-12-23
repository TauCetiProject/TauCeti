/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Schwartz functions in the realised homogeneous Sobolev spaces `\dot W^{s,∞}`

Let `E` be a nontrivial real inner product space of finite dimension `n`, and let `s > -n`. For a
Schwartz function `f` on `E` the function `(2π‖ξ‖)^s 𝓕 f ξ` is integrable: its only singularity is
at the origin, where `‖ξ‖^s` is integrable. So its inverse Fourier transform is a bounded uniformly
continuous function `|D|^s f`, given by an absolutely convergent integral. We show that `f` is an
element of the realised homogeneous Sobolev space `\dot W^{s,∞}`
(`TauCeti.HomogeneousSobolevSpace F φ s ∞`) with this Riesz derivative.

The point that needs an argument is that `|D|^s f` vanishes at low frequencies. This holds for the
inverse Fourier transform of every integrable function `h`: the low-pass truncations are the inverse
Fourier transforms of `φ (2^{-a} ·) h`, and these functions tend to `0` in `L¹` as `a → -∞`. For
bounded functions in general it fails, as the constants show.

On `ℝ⁴` the range of orders contains `-2 < s < 0`, for which the spaces `\dot W^{s,∞}` appear in
the study of the Yang–Mills heat flow.

## Main declarations

* `TemperedDistribution.toTemperedDistribution_mem_vanishingAtLowFrequencies_of_fourierInv`:
  the inverse Fourier transform of an integrable function vanishes at low frequencies.
* `TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_toTemperedDistributionCLM`: Schwartz functions
  as elements of `\dot W^{s,∞}`, `s > -n`, with uniformly continuous Riesz derivative.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴`).
-/

public section

noncomputable section

open Filter Topology MeasureTheory FourierTransform Distribution Module
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : Lp F p (volume : Measure E)} {h : E → F}

/-- The tempered distribution of an `Lᵖ` function that is the inverse Fourier transform `𝓕⁻ h` of an
integrable function `h` is the inverse Fourier transform of the distribution of `h`. -/
private theorem toTemperedDistribution_eq_fourierInv (hh : Integrable h) (hg : g =ᵐ[volume] 𝓕⁻ h) :
    (g : 𝓢'(E, F)) = 𝓕⁻ (((memLp_one_iff_integrable.2 hh).toLp h :
      Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) := by
  ext η
  rw [Lp.fourierInv_toTemperedDistribution_apply _ hh (MemLp.coeFn_toLp _),
    Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- A Fourier multiplier with symbol `σ` of temperate growth, applied to the inverse Fourier
transform of an integrable function `h`, pairs with a Schwartz function `η` as `∫ σ (𝓕⁻ η) • h`. -/
private theorem fourierMultiplierCLM_apply_of_ae_eq_fourierInv (hh : Integrable h)
    (hg : g =ᵐ[volume] 𝓕⁻ h) {σ : E → ℂ} (hσ : σ.HasTemperateGrowth) (η : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F σ (g : 𝓢'(E, F)) η = ∫ ξ, (σ ξ * 𝓕⁻ η ξ) • h ξ := by
  rw [fourierMultiplierCLM_apply, toTemperedDistribution_eq_fourierInv hh hg,
    FourierTransform.fourier_fourierInv_eq, fourierInv_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ((memLp_one_iff_integrable.2 hh).coeFn_toLp.mono fun ξ hξ ↦ ?_)
  simp only [hξ, SchwartzMap.smulLeftCLM_apply_apply hσ, smul_eq_mul]

/-- **Inverse Fourier transforms of integrable functions vanish at low frequencies.** On a
nontrivial space, if an `Lᵖ` function `g`, for instance a bounded one, is the inverse Fourier
transform of an integrable function `h`, then it lies in `𝓢'_h`. -/
theorem toTemperedDistribution_mem_vanishingAtLowFrequencies_of_fourierInv [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (hh : Integrable h) (hg : g =ᵐ[volume] 𝓕⁻ h) :
    (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ := by
  rw [mem_vanishingAtLowFrequencies_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro η
  have hφ (a : ℤ) : (fun ξ : E ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by
    rw [← φ.coe_lowPassSchwartz (zpow_ne_zero a two_ne_zero)]
    exact SchwartzMap.hasTemperateGrowth _
  simp only [fourierMultiplierCLM_apply_of_ae_eq_fourierInv hh hg (hφ _), zero_apply]
  rw [← integral_zero E F (μ := volume)]
  -- The integrand is dominated by a multiple of `‖h‖`, and is eventually zero at each `ξ ≠ 0`.
  have hηcont : Continuous (𝓕⁻ η : 𝓢(E, ℂ)) := (𝓕⁻ η).continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖(𝓕⁻ η : 𝓢(E, ℂ)) ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (𝓕⁻ η).decay 0 0
    exact ⟨C, fun ξ ↦ by simpa using hC.2 ξ⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ C * ‖h ξ‖)
    (Eventually.of_forall fun a ↦ ?_) (Eventually.of_forall fun a ↦ ae_of_all _ fun ξ ↦ ?_)
    (hh.norm.const_mul C) ?_
  · exact (((hφ a).1.continuous.mul hηcont).aestronglyMeasurable).smul hh.aestronglyMeasurable
  · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (hC ξ)
  · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
    have hlt := (TauCeti.tendsto_zpow_atBot_nhds_zero_of_one_lt (one_lt_two (α := ℝ))).eventually
      (gt_mem_nhds (div_pos (norm_pos_iff.2 hξ) φ.rOut_pos))
    refine tendsto_const_nhds.congr' (hlt.mono fun a ha ↦ ?_)
    dsimp only
    rw [φ.apply_inv_smul_eq_zero_of_le_norm (zpow_pos two_pos a)
      ((lt_div_iff₀ φ.rOut_pos).1 ha).le, Complex.ofReal_zero, zero_mul, zero_smul]

end TemperedDistribution

namespace TauCeti.HomogeneousSobolevSpace

open TemperedDistribution

omit [CompleteSpace F] in
/-- The Riesz symbol of order `s > -n` times the Fourier transform of a Schwartz function is
integrable. -/
theorem integrable_rpow_smul_fourier [Nontrivial E] {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s)
    (f : 𝓢(E, F)) :
    Integrable fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : 𝓢(E, F)) ξ := by
  have hmeas : Measurable fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) := by fun_prop
  refine (((𝓕 f).integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hs).const_mul
    ((2 * Real.pi) ^ s)).mono' (hmeas.aestronglyMeasurable.smul
      (𝓕 f).continuous.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ le_of_eq ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg ξ), mul_assoc]

/-- **Schwartz functions lie in `\dot W^{s,∞}` for `s > -n`**, where `n ≥ 1` is the dimension of
`E`. The Riesz derivative of order `s` of a Schwartz function `f` is the uniformly continuous
function `𝓕⁻ ((2π‖ξ‖)^s 𝓕 f)`. -/
theorem exists_toDistr_eq_toTemperedDistributionCLM [Nontrivial E] (φ : ContDiffBump (0 : E))
    {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) (f : 𝓢(E, F)) :
    ∃ u : HomogeneousSobolevSpace F φ s ∞, u.toDistr = f.toTemperedDistributionCLM E F volume ∧
      u.rieszDeriv =ᵐ[volume]
        𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : 𝓢(E, F)) ξ) ∧
      UniformContinuous
        (𝓕⁻ fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : 𝓢(E, F)) ξ) := by
  set h : E → F := fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : 𝓢(E, F)) ξ
  have hh : Integrable h := integrable_rpow_smul_fourier hs f
  have hcont : Continuous (𝓕⁻ h) := hh.continuous_fourierInv
  have hbdd (x : E) : ‖𝓕⁻ h x‖ ≤ ∫ ξ, ‖h ξ‖ := by
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Circle.norm_smul])
  have hmem : MemLp (𝓕⁻ h) ∞ (volume : Measure E) :=
    memLp_top_of_bound hcont.aestronglyMeasurable _ (ae_of_all _ hbdd)
  -- By the Riemann–Lebesgue lemma `𝓕⁻ h` vanishes at infinity, so it is uniformly continuous.
  have hunif : UniformContinuous (𝓕⁻ h) := by
    refine hcont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
    have hneg : 𝓕⁻ h = fun x ↦ 𝓕 h (-x) := funext fun x ↦ Real.fourierInv_eq_fourier_neg h x
    rw [hneg]
    exact (tendsto_integral_exp_inner_smul_cocompact h).comp
      (Homeomorph.neg E).isClosedEmbedding.tendsto_cocompact
  have hf : f.toTemperedDistributionCLM E F volume ∈ vanishingAtLowFrequencies F φ := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 1), mem_vanishingAtLowFrequencies_iff]
    exact tendsto_fourierMultiplierCLM_two_zpow_atBot φ ENNReal.one_ne_top _
  refine ⟨⟨f.toTemperedDistributionCLM E F volume, hf, hmem.toLp _,
    toTemperedDistribution_mem_vanishingAtLowFrequencies_of_fourierInv φ hh hmem.coeFn_toLp,
    fun j ↦ ?_⟩, rfl, hmem.coeFn_toLp, hunif⟩
  -- Both sides pair with `η` as `∫ (2π‖ξ‖)^s ψⱼ (𝓕⁻ η) • 𝓕 f`.
  ext η
  rw [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_apply_of_ae_eq_fourierInv hh hmem.coeFn_toLp
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, fourierMultiplierCLM_apply,
    fourier_toTemperedDistributionCLM_eq, fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans
    (SchwartzMap.toTemperedDistributionCLM_apply_apply volume (𝓕 f) _).symm
  rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]
  simp only [h, φ.coe_littlewoodPaleyPiece, smul_smul, Complex.real_smul, smul_eq_mul]
  congr 1
  ring

end TauCeti.HomogeneousSobolevSpace
