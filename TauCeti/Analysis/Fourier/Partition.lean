/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous

/-!
# Inverse Fourier integrals over frequency partitions

Splitting integrable frequency data among countably many disjoint bands gives an
unconditionally convergent sum at every spatial point. This allows finite estimates
for band projections to pass to the full inverse transform without assuming that
the projections are bounded on the ambient function space.
-/

public section

open scoped FourierTransform Real RealInnerProductSpace
open Set Function

namespace MeasureTheory.Integrable

variable {V E ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Countable ι]

/-- At every spatial point the inverse transforms of the restrictions to almost disjoint
frequency bands sum to the inverse transform, provided the bands cover the data up to
null sets. -/
theorem hasSum_fourierInv_indicator {a : V → E} (ha : Integrable a)
    {S : ι → Set V} (hm : ∀ i, NullMeasurableSet (S i) volume)
    (hd : Pairwise (AEDisjoint volume on S)) (hcov : ∀ᵐ ξ, ξ ∉ (⋃ i, S i) → a ξ = 0)
    (x : V) :
    HasSum (fun i ↦ 𝓕⁻ ((S i).indicator a) x) (𝓕⁻ a x) := by
  have hi : Integrable (fun ξ ↦ 𝐞 ⟪ξ, x⟫ • a ξ) :=
    ha.fourierChar_smul (by fun_prop)
  have h := hasSum_integral_iUnion_ae hm hd hi.integrableOn
  have hz : ∀ᵐ ξ, ξ ∉ (⋃ i, S i) → 𝐞 ⟪ξ, x⟫ • a ξ = 0 :=
    hcov.mono fun ξ hξ hnot ↦ by rw [hξ hnot, smul_zero]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz] at h
  simp only [Real.fourierInv_eq]
  refine h.congr_fun fun i ↦ ?_
  rw [← integral_indicator₀ (hm i), Set.indicator_smul]

end MeasureTheory.Integrable
