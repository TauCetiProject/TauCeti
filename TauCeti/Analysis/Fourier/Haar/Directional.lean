/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Fourier
public import TauCeti.Analysis.Fourier.Haar.Grid.Multiplier
public import TauCeti.Analysis.Fourier.Multiplier.Prod
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Continuous

/-!
# Directional dyadic Haar multipliers

The deterministic estimate for even Haar convolutions on the line gives a multiplier
bound along any unit direction. Apply `fourierMultiplierBound_comp_inner_iff` to the
entire sum to retain a constant independent of the number of scales. This lets a single
coordinate control the Haar filters used to localize Whitney cubes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemma 5.3.21 and §5.5.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {B : ℝ≥0}

/-- Every finite combination of distinct dyadic Haar correlation filters with coefficients
in the closed unit disk has Fourier multiplier bound `B` along any unit direction, where
`B` is a complex UMD cube bound. -/
theorem UMD.CubeBound.fourierMultiplierBound_sum_fourier_shiftCorrelation_haarStep
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hB : UMD.CubeBound ℂ X p B)
    (hp : 1 ≤ p) (ht : p ≠ ∞) {v : V} (hv : ‖v‖ = 1)
    (t : Finset ι) (j : ι → ℤ) (hj : InjOn j t) (c : ι → ℂ) (hc : ∀ i ∈ t, ‖c i‖ ≤ 1) :
    FourierMultiplierBound p (fun ξ : V ↦ (∑ i ∈ t, c i *
      𝓕 (fun y ↦ (shiftCorrelation (E := ℝ) haarStep y : ℂ))
        ((2 : ℝ) ^ j i * ⟪ξ, v⟫)) • ContinuousLinearMap.id ℂ X) B := by
  let φ : ℝ → ℂ := fun y ↦ (shiftCorrelation haarStep y : ℝ)
  let w (i : ι) (ξ : ℝ) := 𝓕 φ ((2 : ℝ) ^ j i * ξ)
  have hi : Integrable φ := (integrable_shiftCorrelation integrable_haarStep).ofReal
  have hw (i : ι) : MemLp (w i) ∞ volume :=
    memLp_top_of_bound (hi.continuous_fourier.comp (by fun_prop :
      Continuous fun ξ : ℝ ↦ (2 : ℝ) ^ j i * ξ)).aestronglyMeasurable
      (∫ y, ‖φ y‖) (.of_forall fun _ ↦ Real.norm_fourier_le_integral_norm φ _)
  have hsum : MemLp (fun ξ ↦ ∑ i ∈ t, c i * w i ξ) ∞ volume :=
    memLp_finsetSum _ fun i _ ↦ (hw i).const_smul (c i)
  have hp0 := (zero_lt_one.trans_le hp).ne'
  apply (fourierMultiplierBound_comp_inner_iff hp0 hv
    (fun ξ ↦ (∑ i ∈ t, c i * w i ξ) • ContinuousLinearMap.id ℂ X)).mpr
  refine FourierMultiplierBound.of_eLpNorm_le hp0 (hsum.isFourierSymbol_smul_id X) ?_
  intro g hg hgp
  have he : (fun ξ ↦ ((∑ i ∈ t, c i * w i ξ) • ContinuousLinearMap.id ℂ X) (g ξ)) =
      ∑ i ∈ t, c i • (fun ξ ↦ w i ξ • g ξ) := by
    ext ξ
    simp [Finset.sum_smul, mul_smul]
  rw [he, Real.fourierInv_finsetSum t (g := fun i ↦ c i • (fun ξ ↦ w i ξ • g ξ))
    fun i _ ↦ (hg.smul_of_top_right (hw i)).smul (c i)]
  simpa only [Real.fourierInv_const_smul, w, φ,
    fourierInv_smul_fourier_shiftCorrelation_haarStep hg (zpow_pos two_pos _),
    mul_one, Finset.sum_fn, Pi.smul_apply] using
      hB.eLpNorm_sum_smul_dyadic_convolution_haarStep_le hp ht hgp zero_lt_one t j hj c hc

end TauCeti
