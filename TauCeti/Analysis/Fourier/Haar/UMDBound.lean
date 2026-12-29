/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
public import TauCeti.Analysis.Fourier.Haar.HilbertBound
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Fourier.Multiplier.Bidual
import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.ScalarField

/-!
# The Hilbert transform on UMD spaces

Averaging Petermichl's dyadic shift over random dyadic grids of the line turns the martingale
bound for the shift into a bound for consecutive dyadic sums of dilates of the Petermichl
correlation kernel, with the same constant: the product of the lower and upper real-sign
randomized martingale constants. Through the logarithmic averaging of these kernels, this
bounds the line Hilbert transform on Bochner `Lᵖ(ℝ; X)` by twice that product, for every
complex Banach space `X` whose two one-sided randomized constants are finite.

## Main results

* `TauCeti.norm_sum_addConvolutionL_petermichlCorrelation_le`: the dyadic Petermichl
  convolution bound.
* `TauCeti.fourierMultiplierBound_hilbert_two_mul_of_randomBound`: the Hilbert transform has
  multiplier norm at most `2 βₓ⁻ βₓ⁺`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, Theorem 5.1.13.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Consecutive dyadic sums of the `L¹`-normalized dilates of the Petermichl correlation
kernel are bounded on Bochner `Lᵖ(ℝ; X)` by the product of the lower and upper real-sign
randomized martingale constants, at every base scale `r > 0`. -/
theorem norm_sum_addConvolutionL_petermichlCorrelation_le {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞)
    (f : Lp X p (volume : Measure ℝ)) (m n : ℤ) {r : ℝ} (hr : 0 < r) :
    ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL volume p
      ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
        ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ (A * B : ℝ≥0) * ‖f‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hf := Lp.memLp f
  -- Each summand is represented by the convolution with the dilated correlation kernel.
  have hconv (j : ℤ) : (Lp.addConvolutionL volume p
      ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
        ((2 : ℝ) ^ j * r)).toL1 _) f : ℝ → X) =ᵐ[volume]
      (fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation petermichlGenerator
        (t / ((2 : ℝ) ^ j * r))) ⋆ (f : ℝ → X) := by
    refine (Lp.coeFn_addConvolutionL _ _).trans (Filter.EventuallyEq.of_eq ?_)
    rw [convolution_congr _ (Integrable.coeFn_toL1 _) (ae_eq_refl _)]
    congr 1
    funext t
    simp only [Module.finrank_self, pow_one, smul_eq_mul, petermichlCorrelation_def,
      div_eq_inv_mul]
  have hsum := (Lp.coeFn_finsetSum (Finset.Ico m n) _).trans
    (eventuallyEq_sum fun j _ ↦ hconv j)
  -- Average the random-grid shift bound over the grid digits.
  have hbound := eLpNorm_sum_dyadic_convolution_le_of_randomHaarShiftGeneration_bound
    hp1 hp hr measurable_petermichlGenerator norm_petermichlGenerator_le
    support_petermichlGenerator_subset (hf.locallyIntegrable hp1) (Finset.Ico m n)
    (fun _ ↦ (1 : ℝ)) ((A * B : ℝ≥0) * eLpNorm f p volume)
    (.of_forall fun ω ↦ by
      simpa only [one_smul] using eLpNorm_sum_randomHaarShiftGeneration_le
        petermichlGenerator_eq_sum (fun i _ ↦ by simp) hA hB hp1 hp hf hr ω m n)
  simp only [one_smul] at hbound
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsum, Finset.sum_fn]
  calc _ ≤ ((A * B : ℝ≥0) * eLpNorm f p volume).toReal :=
        ENNReal.toReal_mono (by finiteness) hbound
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- **The Hilbert transform on UMD spaces.** On Bochner `Lᵖ(ℝ; X)` for a complex Banach space
`X` and finite `p ≥ 1`, the Hilbert multiplier `-i sgn ξ` is bounded by twice the product of
the lower and upper real-sign randomized martingale constants of `X`. -/
theorem fourierMultiplierBound_hilbert_two_mul_of_randomBound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A B : ℝ≥0} (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) :
    FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (2 * (A * B)) :=
  fourierMultiplierBound_hilbert_two_mul_of_petermichl_dyadic_sum_le hp fun f m n _r hr ↦
    norm_sum_addConvolutionL_petermichlCorrelation_le hA hB hp f m n
      (zero_lt_one.trans_le hr.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- At conjugate real exponents the line Hilbert bound and the complex UMD cube bound
transfer to the strong dual with the same constants. -/
theorem FourierMultiplierBound.hilbert_and_cubeBound_dual {p q : ℝ} {B C : ℝ≥0}
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ E) C)
    (hB : UMD.CubeBound ℂ E (.ofReal p) B) (hpq : p.HolderConjugate q) :
    FourierMultiplierBound (.ofReal q)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ E)) C ∧
      UMD.CubeBound ℂ (StrongDual ℂ E) (.ofReal q) B := by
  have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  refine ⟨?_, UMD.cubeBound_dual_iff.mpr hB⟩
  rw [fourierMultiplierBound_iff_norm_le,
    fourierMultiplierNorm_scalar_dual (p := .ofReal p)
      (measurable_rieszSymbol _).aestronglyMeasurable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  exact h.norm_le

/-- Real-sign UMD gives finite, admissible optimal constants for both complex cube
transforms and the line Hilbert transform at every finite exponent at least one. -/
theorem cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) (hX : UMD.beta ℝ E p ≠ ∞) :
    let H := fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ E
    UMD.beta ℂ E p ≠ ∞ ∧ UMD.CubeBound ℂ E p (UMD.beta ℂ E p).toNNReal ∧
      fourierMultiplierNorm p H ≠ ∞ ∧
      FourierMultiplierBound p H (fourierMultiplierNorm p H).toNNReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hβ := (UMD.beta_complex_ne_top_iff_real hp).mpr hX
  have hB := UMD.cubeBound_beta_toNNReal hβ
  have hr := hB.randomBound hp ht
  have hH := (fourierMultiplierBound_hilbert_two_mul_of_randomBound
    (hr false) (hr true) ht).norm_le.trans_lt ENNReal.coe_lt_top
  exact ⟨hβ, hB, hH.ne, fourierMultiplierBound_norm_toNNReal hH.ne⟩

end TauCeti
