/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Average
public import TauCeti.Probability.Distributions.Steinhaus.Product

/-!
# Steinhaus contraction for line Haar generations

Replacing the Haar step by any generator supported on the unit cell and bounded by one
contracts the independent unit-circle randomized norm of line Haar generations. The comparison
holds pointwise, on the product with the spatial measure, and after averaging random dyadic
grids to obtain correlation convolutions. There is no loss depending on the depth of a Haar
block generator or on the number of scales.

The input to the convolution estimate is a bound for the randomized original Haar generations.
Thus an upper one-sided martingale estimate can be used without a lower one-sided constant.
The pointwise and product comparisons include the infinite exponent and need no completeness
assumption on the complex normed fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (randomized Haar shifts).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal Convolution

namespace TauCeti

variable {ι Ω X : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {μ : Measure Ω} {ε : ι → Ω → Circle} {p : ℝ≥0∞}

/-- Bounded generator replacement contracts independent phase randomization at each spatial
point. The inputs, translations and evaluation points may differ between the summands. -/
theorem eLpNorm_sum_phase_smul_haarShiftGeneration_le
    (hε : IndependentPhases μ ε) (hp : 1 ≤ p)
    (k : ι → ℝ → ℝ) (hk : ∀ i t, ‖k i t‖ ≤ 1)
    (hks : ∀ i, Function.support (k i) ⊆ Ico 0 1)
    (f : ι → ℝ → X) (a x : ι → ℝ) :
    eLpNorm (fun ω ↦ ∑ i, (ε i ω : ℂ) • haarShiftGeneration (k i) (f i) (a i) (x i)) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, (ε i ω : ℂ) •
        haarShiftGeneration haarStep (f i) (a i) (x i)) p μ := by
  let t (i : ι) := k i (Int.fract (x i - a i)) * haarStep (Int.fract (x i - a i))
  have ht (i : ι) : ‖(t i : ℂ)‖ ≤ 1 := by
    simpa only [t, Complex.norm_real, norm_mul, mul_one] using
      mul_le_mul (hk i _) (norm_haarStep_le _) (norm_nonneg _) zero_le_one
  have he (ω : Ω) (i : ι) :
      (ε i ω : ℂ) • haarShiftGeneration (k i) (f i) (a i) (x i) =
        ((t i : ℂ) * ε i ω) • haarShiftGeneration haarStep (f i) (a i) (x i) := by
    rw [haarShiftGeneration_eq_smul_haarShiftGeneration_haarStep (hks i),
      ← Complex.coe_smul, smul_smul, mul_comm]
  simp_rw [he]
  exact hε.eLpNorm_sum_mul_smul_le _ ht hp

/-- Bounded generator replacement contracts the joint spatial and phase norm on a fixed
random dyadic grid. Arbitrary finite selections of scales, including repeated scales, are
allowed. The spatial measure and the dilation parameter are unrestricted. -/
theorem eLpNorm_sum_phase_smul_randomHaarShiftGeneration_prod_le
    (hε : IndependentPhases μ ε) (hp : 1 ≤ p) {k : ℝ → ℝ}
    (hk : Measurable k) (hkn : ∀ t, ‖k t‖ ≤ 1)
    (hks : Function.support k ⊆ Ico 0 1) {f : ℝ → X}
    (hf : AEStronglyMeasurable f volume) (r : ℝ) (j : ι → ℤ)
    (ω : ℤ → Fin 2) (σ : Measure ℝ) :
    eLpNorm (fun z : ℝ × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      randomHaarShiftGeneration k f r (j i) ω z.1) p (σ.prod μ) ≤
    eLpNorm (fun z : ℝ × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      randomHaarShiftGeneration haarStep f r (j i) ω z.1) p (σ.prod μ) := by
  have hm (l : ℝ → ℝ) (hl : Measurable l) (i : ι) :
      AEStronglyMeasurable (fun x ↦ randomHaarShiftGeneration l f r (j i) ω x) σ :=
    ((stronglyMeasurable_randomHaarShiftGeneration hl hf r (j i)).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine hε.eLpNorm_sum_smul_prod_le_of_exists_smul hp
    (fun i x ↦ randomHaarShiftGeneration haarStep f r (j i) ω x)
    (fun i x ↦ randomHaarShiftGeneration k f r (j i) ω x)
    (hm haarStep measurable_haarStep) (hm k hk) ?_
  refine Filter.Eventually.of_forall fun x i ↦ ?_
  let u := Int.fract (x / ((2 : ℝ) ^ j i * r) -
    randomDyadicOffset ω (j i) / (2 : ℝ) ^ j i)
  refine ⟨((k u * haarStep u : ℝ) : ℂ), ?_, ?_⟩
  · simpa only [Complex.norm_real, norm_mul, mul_one] using
      mul_le_mul (hkn u) (norm_haarStep_le u) (norm_nonneg _) zero_le_one
  · simpa only [randomHaarShiftGeneration_def, Complex.coe_smul] using
      haarShiftGeneration_eq_smul_haarShiftGeneration_haarStep hks
        (fun y ↦ f (((2 : ℝ) ^ j i * r) * y))
        (randomDyadicOffset ω (j i) / (2 : ℝ) ^ j i) (x / ((2 : ℝ) ^ j i * r))

variable [CompleteSpace X]

/-- A common bound for phase-randomized original Haar generations on almost every grid
bounds phase-randomized dyadic correlation convolutions of any unit-cell generator bounded
by one. Averaging the grids and replacing the generator both preserve the constant. -/
theorem
    eLpNorm_sum_phase_smul_dyadic_convolution_prod_le_of_randomHaarShiftGeneration_haarStep_bound
    (hε : IndependentPhases μ ε) (hp : 1 ≤ p) (hp_top : p ≠ ∞) {k : ℝ → ℝ}
    (hk : Measurable k) (hkn : ∀ t, ‖k t‖ ≤ 1)
    (hks : Function.support k ⊆ Ico 0 1) {f : ℝ → X} (hf : LocallyIntegrable f)
    {r : ℝ} (hr : 0 < r) (j : ι → ℤ) (C : ℝ≥0∞)
    (hC : ∀ᵐ ω ∂randomDyadicGridLaw,
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
        randomHaarShiftGeneration haarStep f r (j i) ω z.1) p (volume.prod μ) ≤ C) :
    eLpNorm (fun z : ℝ × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ *
        shiftCorrelation k (t / ((2 : ℝ) ^ j i * r))) ⋆ f) z.1) p (volume.prod μ) ≤ C := by
  have := hε.independent.isProbabilityMeasure
  refine eLpNorm_sum_smul_dyadic_convolution_prod_le_of_randomHaarShiftGeneration_bound
    hp hp_top hr hk hkn hks hf Finset.univ j (fun i ω ↦ (ε i ω : ℂ))
    (fun i ↦ (Circle.measurable_coe.comp (hε.measurable i)).aestronglyMeasurable) C ?_
  filter_upwards [hC] with ω hω
  exact (eLpNorm_sum_phase_smul_randomHaarShiftGeneration_prod_le
    hε hp hk hkn hks hf.aestronglyMeasurable r j ω volume).trans hω

end TauCeti
