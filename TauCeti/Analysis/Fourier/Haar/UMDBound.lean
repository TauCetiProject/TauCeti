/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
public import TauCeti.Analysis.Fourier.Haar.HilbertBound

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

end TauCeti
