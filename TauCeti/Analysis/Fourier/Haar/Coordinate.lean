/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.WhitneyCutoff
public import TauCeti.Analysis.Fourier.Multiplier.Directional
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# From line Haar convolutions to localized Mihlin estimates

On the dilates of one Whitney shape, choose a coordinate separated from zero. Assume a
randomized line convolution bound `A` for dilates of the even Haar correlation and a line
Hilbert transform bound `C` on either fibre. For a symbol with Mihlin bound `B`, the localized
outputs of a *single* input with `a` reciprocal Haar factors then have randomized bound
`9 ^ (a + 1) B C ^ d A` in dimension `d`. In particular, one reciprocal factor allows the dual
estimate to restore the missing Haar factor when summing the pieces.

The convolution kernel at scale `k` is dilated by `2 ^ (k + 1)`, so its Fourier factor
samples the selected coordinate at `ξ j / 2 ^ k / 2`. This is the normalization in
`MihlinBound.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Convolution RealInnerProductSpace

namespace TauCeti

variable {d ι X Y : Type*} [Fintype d] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle}
  {p : ℝ≥0∞} {B C : ℝ≥0} {A : ℝ≥0∞}

/-- Filtering by the Haar correlation in a single coordinate preserves `Lᵖ` membership
of the inverse transform at each dyadic scale. -/
theorem memLp_fourierInv_fourier_shiftCorrelation_haarStep_smul (hp : 1 ≤ p) (j : d) (k : ℤ)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    MemLp (𝓕⁻ fun ξ : EuclideanSpace ℝ d ↦
      𝓕 (fun y ↦ ((shiftCorrelation haarStep y : ℝ) : ℂ)) (ξ j / 2 ^ k / 2) • g ξ) p volume := by
  classical
  have hK : Integrable (fun y ↦ ((shiftCorrelation haarStep y : ℝ) : ℂ)) :=
    (integrable_shiftCorrelation integrable_haarStep).ofReal
  simpa only [real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul, inv_mul_eq_div, div_div] using hK.memLp_fourierInv_fourier_inner_smul hg hgp hp
      (((2 : ℝ) ^ k * 2)⁻¹ • EuclideanSpace.single j (1 : ℝ))

/-- The inverse transforms filtered by the coordinate Haar factors satisfy the same
randomized estimate as the corresponding convolutions on the line. -/
theorem eLpNorm_sum_fourierInv_fourier_shiftCorrelation_haarStep_smul_le_of_convolution
    [SFinite (Measure.pi fun _ : ι ↦ ν)] (j : d) (k : ι → ℤ)
    (hA : ∀ f : ℝ → X, MemLp f p volume →
      eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        ((fun t ↦ (2 : ℝ) ^ (k i + 1) *
          shiftCorrelation haarStep (2 ^ (k i + 1) * t)) ⋆ f) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤ A * eLpNorm f p volume)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ : EuclideanSpace ℝ d ↦
        𝓕 (fun y ↦ ((shiftCorrelation haarStep y : ℝ) : ℂ)) (ξ j / 2 ^ k i / 2) • g ξ) z.1)
          p (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤ A * eLpNorm (𝓕⁻ g) p volume := by
  classical
  let v := EuclideanSpace.single j (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let K (i : ι) (t : ℝ) := (2 : ℝ) ^ (k i + 1) * shiftCorrelation haarStep (2 ^ (k i + 1) * t)
  have hK (i : ι) : Integrable (K i) :=
    ((integrable_shiftCorrelation integrable_haarStep).comp_mul_left'
      (R := (2 : ℝ) ^ (k i + 1)) (by positivity)).const_mul _
  let φ : ℝ → ℂ := fun t ↦ (shiftCorrelation haarStep t : ℝ)
  have hφ (i : ι) (ξ : EuclideanSpace ℝ d) :
      𝓕 (fun t ↦ (K i t : ℂ)) ⟪ξ, v⟫ = 𝓕 φ (ξ j / 2 ^ k i / 2) := by
    have hc : 0 < ((2 : ℝ) ^ (k i + 1))⁻¹ := by positivity
    have he : ((2 : ℝ) ^ (k i + 1))⁻¹ • ξ j = ξ j / 2 ^ k i / 2 := by
      rw [smul_eq_mul, inv_mul_eq_div, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
        div_div]
    simpa only [v, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, K,
      Module.finrank_self, pow_one, inv_inv, he, φ, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul] using fourier_inv_pow_finrank_smul_comp_inv_smul φ hc (ξ j)
  have hb := eLpNorm_sum_smul_fourierInv_fourier_inner_smul_le_of_convolution
    (K := fun i t ↦ (K i t : ℂ)) (fun i ↦ (hK i).ofReal)
    (μ := Measure.pi fun _ : ι ↦ ν) (r := fun i z ↦ (z i : ℂ))
    (fun i ↦ (Circle.measurable_coe.comp (measurable_pi_apply i)).aestronglyMeasurable)
    (by
      intro f hf
      simpa only [convolution_lsmul, Complex.coe_smul, K] using hA f hf) hv hg hgp
  simpa only [hφ] using hb

namespace MihlinBound

variable [CompleteSpace X] [DecidableEq d] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Given a line Hilbert transform bound `C` on either fibre and a randomized line
convolution bound `A` for the even Haar correlation, the localized Mihlin estimate on a
Whitney orbit with `a` reciprocal factors has constant `9 ^ (a + 1) B C ^ d A` in dimension
`d`. The exponent of `A` is one for all `d` and `a`. -/
theorem randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le_of_convolution
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : MihlinBound p.toReal m B)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (a : ℕ)
    {s : d → Fin 4} {j : d} (hj : s j = 0 ∨ s j = 3) (k : ι → ℤ)
    (hA : ∀ f : ℝ → X, MemLp f p volume →
      eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        ((fun t ↦ (2 : ℝ) ^ (k i + 1) *
          shiftCorrelation haarStep (2 ^ (k i + 1) * t)) ⋆ f) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤ A * eLpNorm f p volume)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        (fun η ↦ (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
          (η j / 2 ^ k i / 2))⁻¹ ^ a • m η) ξ) (g ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 ^ (a + 1) * B * C ^ Fintype.card d : ℝ≥0) * A * eLpNorm (𝓕⁻ g) p volume := by
  let φ : ℝ → ℂ := fun t ↦ (shiftCorrelation haarStep t : ℝ)
  have hint (i : ι) : Integrable (fun ξ : EuclideanSpace ℝ d ↦ 𝓕 φ (ξ j / 2 ^ k i / 2) • g ξ) := by
    have hi : Integrable φ := (integrable_shiftCorrelation integrable_haarStep).ofReal
    let u : EuclideanSpace ℝ d → ℝ := fun ξ ↦ ξ j / 2 ^ k i / 2
    have hu : Continuous u := by unfold u; fun_prop
    exact hg.bdd_smul (∫ t, ‖φ t‖) (hi.continuous_fourier.comp hu).aestronglyMeasurable
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm φ (u ξ))
  have hmem (i : ι) := memLp_fourierInv_fourier_shiftCorrelation_haarStep_smul
    hp j (k i) hg hgp
  have hbound := eLpNorm_sum_fourierInv_fourier_shiftCorrelation_haarStep_smul_le_of_convolution
    (ν := ν) j k hA hg hgp
  rw [mul_assoc]
  exact (hm.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le
    (ν := ν) hH hp hp_top a hj k (fun _ ↦ g) hint hmem).trans (mul_le_mul_right hbound _)

end MihlinBound

end TauCeti
