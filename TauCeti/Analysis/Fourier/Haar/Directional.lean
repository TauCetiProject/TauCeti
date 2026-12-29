/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Fourier
public import TauCeti.Analysis.Fourier.Haar.Grid.Multiplier
public import TauCeti.Analysis.Fourier.Multiplier.Prod
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Directional dyadic Haar multipliers

The deterministic estimate for even Haar convolutions on the line gives a multiplier
bound along any unit direction. Apply `fourierMultiplierBound_comp_inner_iff` to the
entire sum to retain a constant independent of the number of scales. This lets a single
coordinate control the Haar filters used to localize Whitney cubes. The same bound
holds for the randomized sum of these coordinate filters at distinct scales.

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
    hi.memLp_fourier_top.comp_quasiMeasurePreserving_top
      (Measure.quasiMeasurePreserving_smul volume (zpow_pos two_pos (j i)).ne')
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

variable {d : Type*} [Fintype d]

private theorem UMD.CubeBound.coordinate_filter_bound
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (j : d) (k : ι → ℤ) (t : Finset ι) (hk : InjOn k t)
    (c : ι → ℂ) (hc : ∀ i ∈ t, ‖c i‖ ≤ 1) :
    FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ d ↦ (∑ i ∈ t, c i *
      𝓕 (fun y ↦ (shiftCorrelation (E := ℝ) haarStep y : ℂ))
        (ξ j / 2 ^ k i / 2)) • ContinuousLinearMap.id ℂ X) B := by
  classical
  have he (i : ι) (x : ℝ) : (2 : ℝ) ^ (-(k i + 1)) * x = x / 2 ^ k i / 2 := by
    rw [zpow_neg, ← div_eq_inv_mul, zpow_add_one₀ (by norm_num), div_div]
  have hv : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, he] using
    hB.fourierMultiplierBound_sum_fourier_shiftCorrelation_haarStep hp ht hv t
      (fun i ↦ -(k i + 1)) (fun _ hi _ hl hij ↦ hk hi hl (by simpa using hij)) c hc

/-- At distinct dyadic scales, the coordinate Haar filters preserve integrability of
frequency data and Lᵖ membership of their inverse transforms. Randomizing the outputs
by independent circle phases with any common law costs at most the UMD cube bound. -/
theorem UMD.CubeBound.randomized_fourier_shiftCorrelation_haarStep_coord_le
    [Fintype ι] {ν : Measure Circle} [IsProbabilityMeasure ν] {g : EuclideanSpace ℝ d → X}
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (j : d) (k : ι → ℤ) (hk : Function.Injective k) (hg : Integrable g)
    (hgp : MemLp (𝓕⁻ g) p volume) :
    let a := fun i (ξ : EuclideanSpace ℝ d) ↦
      𝓕 (fun y ↦ (shiftCorrelation (E := ℝ) haarStep y : ℂ)) (ξ j / 2 ^ k i / 2) • g ξ
    (∀ i, Integrable (a i)) ∧ (∀ i, MemLp (𝓕⁻ (a i)) p volume) ∧
      eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (a i) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
        B * eLpNorm (𝓕⁻ g) p volume := by
  classical
  intro a
  have ha (i : ι) : Integrable (a i) ∧ MemLp (𝓕⁻ (a i)) p volume := by
    have h := hB.coordinate_filter_bound hp ht j k {i} hk.injOn (fun _ ↦ 1) (by simp)
    simpa only [Finset.sum_singleton, one_mul, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, a] using
        And.intro (h.isFourierSymbol.integrable_apply hg) (h.memLp_and_eLpNorm_le hg hgp).1
  refine ⟨fun i ↦ (ha i).1, fun i ↦ (ha i).2, ?_⟩
  have hcont (i) := (ha i).1.continuous_fourierInv
  have hprod : Continuous (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (a i) z.1) := by fun_prop
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left hprod.aestronglyMeasurable]
  refine (eLpNorm_mono_eNorm hprod.aestronglyMeasurable.eLpNorm_prod_left
    (g := fun _ ↦ B * eLpNorm (𝓕⁻ g) p volume) fun ω ↦ ?_).trans_eq ?_
  · have h := hB.coordinate_filter_bound hp ht j k Finset.univ hk.injOn (fun i ↦ ω i) (by simp)
    have hsum := Real.fourierInv_finsetSum Finset.univ
      (fun i _ ↦ (ha i).1.smul (ω i : ℂ))
    simp only [Real.fourierInv_const_smul, Finset.sum_fn, Pi.smul_apply] at hsum
    rw [eNorm_eq_self, eNorm_eq_self, ← hsum]
    have hle := (h.memLp_and_eLpNorm_le hg hgp).2
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at hle
    simpa only [a, Finset.sum_smul, mul_smul] using hle
  · simp [eLpNorm_const' _ (zero_lt_one.trans_le hp).ne' ht]

end TauCeti
