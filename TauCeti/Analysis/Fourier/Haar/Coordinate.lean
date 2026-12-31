/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Fourier.Haar.Grid.PhaseBound
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Convolution.Directional
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Randomized Haar filters in one coordinate

The upper Steinhaus estimate for dyadic Haar convolutions on the line holds along
every unit direction. For the even Haar correlation we give its Fourier formulation
in the normalization used for Whitney cubes. At scale `k` one divides the selected
frequency coordinate by `2 ^ (k + 1)`, so its absolute value on a separated cube lies
in the reference band `[1/2, 1]`. Only distinct scales are needed for one fixed shape.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemma 5.3.21 and proof of Theorem 5.5.10.
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {ι Ω X : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {ε : ι → Ω → Circle} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} {C : ℝ≥0∞}

/-- Independent phase randomization of dyadic correlation convolutions along a unit
direction costs at most the upper Steinhaus cube bound. The base scale is arbitrary. -/
theorem UMD.SteinhausCubeUpperBound.eLpNorm_sum_phase_smul_directional_convolution_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hC : UMD.SteinhausCubeUpperBound X p (.ofReal p) C)
    (hp : 1 ≤ p) (hε : IndependentPhases μ ε) {e : V} (he : ‖e‖ = 1)
    {k : ℝ → ℝ} (hk : Measurable k) (hkn : ∀ t, ‖k t‖ ≤ 1)
    (hks : Function.support k ⊆ Ico 0 1) {r : ℝ} (hr : 0 < r)
    {j : ι → ℤ} (hj : Function.Injective j) {f : V → X} (hf : MemLp f (.ofReal p) volume) :
    eLpNorm (fun z : V × Ω ↦ ∑ i, (ε i z.2 : ℂ) • ∫ t : ℝ,
      (((2 : ℝ) ^ j i * r)⁻¹ * shiftCorrelation k (t / ((2 : ℝ) ^ j i * r))) •
        f (z.1 - t • e)) (.ofReal p) (volume.prod μ) ≤ C * eLpNorm f (.ofReal p) volume := by
  have := hε.independent.isProbabilityMeasure
  refine eLpNorm_sum_smul_integral_sub_smul_le_of_convolution_le he ?_
    (c := fun i z ↦ (ε i z : ℂ)) (fun i ↦ (hε.measurable i).subtypeVal.aestronglyMeasurable)
    (fun _ hu ↦ eLpNorm_sum_phase_smul_dyadic_convolution_prod_le
      hε hp hC hk hkn hks hu hr hj) hf
  intro i
  have hm := (stronglyMeasurable_shiftCorrelation hk.stronglyMeasurable).measurable
  exact (measurable_const.mul (hm.comp (measurable_id.div_const _))).aestronglyMeasurable

/-- The randomized even Haar filters used on a Whitney shape have the upper Steinhaus
cube bound on the full inverse Fourier core. The same coordinate is used at every scale. -/
theorem UMD.SteinhausCubeUpperBound.eLpNorm_sum_phase_smul_fourierInv_haarStep_le
    {d : Type*} [Fintype d] (hC : UMD.SteinhausCubeUpperBound X p (.ofReal p) C)
    (hp : 1 ≤ p) (hε : IndependentPhases μ ε) (j : d) {k : ι → ℤ} (hk : Function.Injective k)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ ((shiftCorrelation haarStep t : ℝ) : ℂ))
        (ξ j / 2 ^ k i / 2) • g ξ) z.1) (.ofReal p) (volume.prod μ) ≤
          C * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  classical
  let e := EuclideanSpace.single j (1 : ℝ)
  let l (i : ι) := -(k i + 1)
  have hl : Function.Injective l := fun i i' h ↦ hk (by simpa [l] using h)
  have h := hC.eLpNorm_sum_phase_smul_directional_convolution_le hp hε
    (e := e) (by simp [e]) measurable_haarStep norm_haarStep_le support_haarStep_subset
    zero_lt_one hl hgp
  let φ : ℝ → ℂ := fun t ↦ (shiftCorrelation haarStep t : ℝ)
  have hφ : Integrable φ := (integrable_shiftCorrelation integrable_haarStep).ofReal
  have heq (i : ι) (x : EuclideanSpace ℝ d) :
      𝓕⁻ (fun ξ ↦ 𝓕 φ (ξ j / 2 ^ k i / 2) • g ξ) x =
        ∫ t : ℝ, (((2 : ℝ) ^ l i)⁻¹ * shiftCorrelation haarStep (t / 2 ^ l i)) •
          𝓕⁻ g (x - t • e) := by
    have hr : 0 < (2 : ℝ) ^ l i := by positivity
    have hξ (ξ : EuclideanSpace ℝ d) : (2 : ℝ) ^ l i • ⟪e, ξ⟫ = ξ j / 2 ^ k i / 2 := by
      simp only [e, l, EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul,
        zpow_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one, ← div_eq_inv_mul,
        div_div]
    have hconv := (hφ.inv_pow_finrank_smul_comp_inv_smul ((2 : ℝ) ^ l i))
      |>.fourierInv_smul_fourier_inner hg e x
    simp_rw [fourier_inv_pow_finrank_smul_comp_inv_smul φ hr, hξ] at hconv
    simpa only [φ, Module.finrank_self, pow_one, smul_eq_mul, div_eq_inv_mul, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.coe_smul] using hconv
  simp only [mul_one] at h
  simp_rw [← heq] at h
  exact h

end TauCeti
