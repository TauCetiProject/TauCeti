/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.MeasureTheory.Function.Lp.Randomized

/-!
# Extending randomized Fourier multiplier estimates to Bochner Lᵖ

A finite randomized estimate on the full inverse Fourier core extends to arbitrary
Bochner `Lᵖ` inputs, for `1 ≤ p < ∞`, with no change of constant. Each multiplier is
specified by any bounded realization agreeing with its symbol on that core. The finite
family may have distinct symbols; the random coefficients need not be independent.

This applies to coordinate Haar-convolution estimates and localized multiplier families:
frequency calculations can be made on integrable data, while the resulting randomized
estimate holds for all spatial inputs. Neither fibre needs to be separable or reflexive.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.3 and 5.5.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι Ω V X Y : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure Ω} [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite randomized full-core estimate holds for every `Lᵖ` input, with the same
constant, for any bounded realizations of the individual Fourier multipliers. -/
theorem eLpNorm_sum_smul_apply_le_of_fourierInv_bound
    (T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (hp : p ≠ ∞) {m : ι → V → X →L[ℂ] Y}
    (hT : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T i (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ)))
    {r : ι → Ω → ℂ} (hr : ∀ i, MemLp (r i) p ν) {C : ℝ≥0}
    (h : ∀ (a : V → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : V × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume)
    (f : Lp X p (volume : Measure V)) :
    eLpNorm (fun z : V × Ω ↦ ∑ i, r i z.2 • T i f z.1) p (volume.prod ν) ≤
      C * ‖f‖ₑ := by
  refine eLpNorm_sum_smul_apply_le_of_denseRange T hr
    (fourierInvLpDomain.denseRange_toLp hp) ?_ f
  intro a
  have heq : (fun z : V × Ω ↦ ∑ i, r i z.2 •
      T i (fourierInvLpDomain.toLp a) z.1) =ᵐ[volume.prod ν]
      fun z ↦ ∑ i, r i z.2 • 𝓕⁻ (fun ξ ↦ m i ξ ((a : V → X) ξ)) z.1 := by
    have ht (i) := hT i a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)
    simp only [fourierInvLpDomain.toLp_def]
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := ν)).ae
      (ae_all_iff.mpr ht)] with z hz
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (r i z.2 • ·) (hz i)
  rw [eLpNorm_congr_ae heq, Lp.eNorm_def,
    eLpNorm_congr_ae (fourierInvLpDomain.toLp_ae a)]
  exact h a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)

end TauCeti
