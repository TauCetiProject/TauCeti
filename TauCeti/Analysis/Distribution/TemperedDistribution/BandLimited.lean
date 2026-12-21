/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
public import Mathlib.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Topology.Algebra.Support

/-!
# Band-limited `Lᵖ` functions are smooth

Let `f ∈ Lᵖ(E, F)`, `1 ≤ p ≤ ∞`, on a finite-dimensional real inner product space `E`, and suppose
that the Fourier transform of `f`, as a tempered distribution, is supported in a compact set `K`.
Then `f` agrees almost everywhere with a smooth function of temperate growth.

The representative is explicit. Let `χ` be a Schwartz function equal to one near `K`. The Fourier
multiplier with symbol `χ` fixes `f`, so `f` is almost everywhere the convolution
`TemperedDistribution.schwartzConvolution f (𝓕⁻ χ)` of `f` with the Schwartz function `𝓕⁻ χ`, and
such a convolution is smooth at every point. No regularity or decay of `f` is used, so the theorem
covers bounded functions, such as `x ↦ sin (2πRx)`, whose Fourier transform is not a function.

Quantitative bounds for the derivatives of `f` are Bernstein's inequalities, in
`TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein`.

## Main results

* `Distribution.IsVanishingOn.ae_eq_schwartzConvolution_of_fourier`: an `Lᵖ` function is
  reproduced by convolution with `𝓕⁻ χ` if `χ` is one near the support of its Fourier transform.
* `MeasureTheory.MemLp.exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset`,
  `MeasureTheory.MemLp.exists_contDiff_ae_eq_of_dsupport_fourier_subset`: an `Lᵖ` function whose
  Fourier transform has compact support agrees almost everywhere with a smooth function, which
  can be taken of temperate growth.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Exercise 2.3.11, p. 133.
* B. Braams, `lean-SFIT`, `SFIT/Fourier/Distribution.lean`, uses the same convolution argument
  for bounded complex-valued functions whose Fourier transform is supported in a closed ball.
-/

public section

open Distribution Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A band-limited `Lᵖ` function is reproduced by a Schwartz kernel.** If the Fourier transform of
`f ∈ Lᵖ` vanishes on `s` and the Schwartz function `χ` equals one outside a closed subset of `s`
(that is, `tsupport (χ - 1) ⊆ s`), then `f` agrees almost everywhere with its convolution with
`𝓕⁻ χ`, which is defined at every point. -/
theorem Distribution.IsVanishingOn.ae_eq_schwartzConvolution_of_fourier
    {f : Lp F p (volume : Measure E)} {s : Set E}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) s) {χ : 𝓢(E, ℂ)}
    (hχ : tsupport (⇑χ - 1) ⊆ s) :
    f =ᵐ[volume] schwartzConvolution (f : 𝓢'(E, F)) (𝓕⁻ χ) := by
  filter_upwards [ae_eq_fourierInv_convolution_of_isVanishingOn hf hχ] with x hx
  rw [hx, convolution_eq_swap, Lp.schwartzConvolution_toTemperedDistribution,
    SchwartzMap.fourierInv_coe]
  simp only [ContinuousLinearMap.lsmul_apply]

namespace MeasureTheory.MemLp

variable {f : E → F} {K : Set E}

/-- **Band-limited `Lᵖ` functions are smooth of temperate growth.** If `f ∈ Lᵖ` and its Fourier
transform, as a tempered distribution, is supported in a compact set, then `f` agrees almost
everywhere with a smooth function whose derivatives all grow at most polynomially. -/
theorem exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset (hf : MemLp f p)
    (hK : IsCompact K) (hs : dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F)) ⊆ K) :
    ∃ g : E → F, g.HasTemperateGrowth ∧ f =ᵐ[volume] g := by
  obtain ⟨χ, -, -, hχ⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ K)
  have hχK : tsupport (⇑χ - 1) ⊆ Kᶜ :=
    Disjoint.subset_compl_left
      (TauCeti.disjoint_tsupport_iff_eventuallyEq.2 (hχ.mono fun η hη ↦ by simp [hη]))
  have hv := isVanishingOn_compl_dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F))
  exact ⟨_, hasTemperateGrowth_schwartzConvolution _ (𝓕⁻ χ), hf.coeFn_toLp.symm.trans <|
    hv.ae_eq_schwartzConvolution_of_fourier (hχK.trans (Set.compl_subset_compl.2 hs))⟩

/-- **Band-limited `Lᵖ` functions are smooth.** If `f ∈ Lᵖ` and its Fourier transform, as a tempered
distribution, is supported in a compact set, then `f` agrees almost everywhere with a smooth
function. -/
theorem exists_contDiff_ae_eq_of_dsupport_fourier_subset (hf : MemLp f p) (hK : IsCompact K)
    (hs : dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F)) ⊆ K) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g :=
  (hf.exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset hK hs).imp fun _ hg ↦
    ⟨hg.1.1, hg.2⟩

end MeasureTheory.MemLp
