/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound

/-!
# Lower semicontinuity of the Fourier multiplier norm

For operator-norm Bochner-measurable symbols, a common multiplier bound passes to a strong
almost-everywhere limit. The limit need only be measurable on each vector: this follows from
the convergence. No common essential symbol bound is assumed; the wave-packet symbol estimate
supplies it from the multiplier bounds.

The optimal multiplier norm of the limit is at most the liminf of the multiplier norms.
This permits limits of regularized symbols without loss of the operator bound, for example
when a frequency coordinate in a Riesz symbol is frozen. Since dilations preserve multiplier
bounds, the bound of a symbol also passes to every strong limit of its high-frequency dilates
(`TauCeti.FourierMultiplierBound.of_ae_tendsto_natCast_add_one_smul`). The results hold at every
nonzero extended exponent, for arbitrary complex Banach fibres, without reflexivity or
separability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {M : ℕ → V → X →L[ℂ] Y} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- A common Fourier multiplier bound passes to a strong almost-everywhere limit of
operator-norm Bochner-measurable symbols. The exceptional set for strong convergence is common
to all vectors. Neither a separate symbol bound nor operator-norm measurability of the limit
is required. -/
theorem FourierMultiplierBound.of_ae_tendsto (hp : p ≠ 0)
    (hM : ∀ n, AEStronglyMeasurable (M n) volume)
    (hC : ∀ n, FourierMultiplierBound p (M n) C)
    (hlim : ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ M n ξ x) atTop (𝓝 (m ξ x))) :
    FourierMultiplierBound p m C := by
  have hB (n : ℕ) : ∀ᵐ ξ ∂volume, ‖M n ξ‖ ≤ C := by
    obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp (hC n).isFourierSymbol).1
    have hi : LocallyIntegrable (M n) volume :=
      (locallyIntegrable_const B).mono (hM n)
        (hB.mono fun ξ hξ ↦ hξ.trans (le_abs_self B))
    exact ae_norm_symbol_le_of_fourierInv_bound hp hi
      (fun a ha hap _ ↦ ((hC n).memLp_and_eLpNorm_le ha hap).2)
  have hBm : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C := by
    filter_upwards [ae_all_iff.2 hB, hlim] with ξ hξ hξlim
    refine (m ξ).opNorm_le_bound C.coe_nonneg fun x ↦ ?_
    exact le_of_tendsto ((hξlim x).norm)
      (Eventually.of_forall fun n ↦ (M n ξ).le_of_opNorm_le (hξ n) x)
  have hMorbit (n : ℕ) (x : X) : AEStronglyMeasurable (fun ξ ↦ M n ξ x) volume :=
    (isFourierSymbol_iff.mp (hC n).isFourierSymbol).2 x
  have hm : IsFourierSymbol volume m := by
    refine isFourierSymbol_iff.mpr ⟨⟨C, hBm⟩, fun x ↦ ?_⟩
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hMorbit n x)
      (hlim.mono fun ξ hξ ↦ hξ x)
  refine fourierMultiplierBound_iff.mpr ⟨hm, fun a ha hap ↦ ?_⟩
  have hle := eLpNorm_fourierInv_clm_apply_le_of_ae_tendsto hMorbit hB hlim ha
    (fun n ↦ ((hC n).memLp_and_eLpNorm_le ha hap).2)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hap.eLpNorm_lt_top)), hle⟩

/-- The optimal Fourier multiplier norm is lower semicontinuous under strong
almost-everywhere limits of operator-norm Bochner-measurable symbols. This includes sequences
with infinite multiplier norms; when the liminf is finite, a bounded subsequence suffices.
The limit is not required to be operator-norm Bochner measurable. -/
theorem fourierMultiplierNorm_le_liminf (hp : p ≠ 0)
    (hM : ∀ n, AEStronglyMeasurable (M n) volume)
    (hlim : ∀ᵐ ξ ∂volume, ∀ x, Tendsto (fun n ↦ M n ξ x) atTop (𝓝 (m ξ x))) :
    fourierMultiplierNorm p m ≤ atTop.liminf (fun n ↦ fourierMultiplierNorm p (M n)) := by
  by_contra h
  obtain ⟨C, hCinf, hCm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge h)
  obtain ⟨φ, hφ, hCφ⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (h := hCinf))
  have hb (n : ℕ) : FourierMultiplierBound p (M (φ n)) C :=
    fourierMultiplierBound_iff_norm_le.mpr (hCφ n).le
  have hl : ∀ᵐ ξ ∂volume, ∀ x,
      Tendsto (fun n ↦ M (φ n) ξ x) atTop (𝓝 (m ξ x)) := by
    filter_upwards [hlim] with ξ hξ x
    exact (hξ x).comp hφ.tendsto_atTop
  exact (not_lt_of_ge (FourierMultiplierBound.of_ae_tendsto hp (fun n ↦ hM (φ n))
    hb hl).norm_le) hCm

/-- **High-frequency dilation.** A multiplier bound for an operator-norm Bochner-measurable
symbol passes, with the same constant, to every strong almost-everywhere limit of its dilates
`ξ ↦ m₀ ((n + 1) • ξ)`: each dilate has the same multiplier bound. -/
theorem FourierMultiplierBound.of_ae_tendsto_natCast_add_one_smul (hp : p ≠ 0)
    {m₀ : V → X →L[ℂ] Y} (h : FourierMultiplierBound p m₀ C)
    (hm₀ : AEStronglyMeasurable m₀ volume)
    (hlim : ∀ᵐ ξ ∂volume, ∀ x,
      Tendsto (fun n : ℕ ↦ m₀ (((n : ℝ) + 1) • ξ) x) atTop (𝓝 (m ξ x))) :
    FourierMultiplierBound p m C := by
  refine FourierMultiplierBound.of_ae_tendsto hp (M := fun n ξ ↦ m₀ (((n : ℝ) + 1) • ξ))
    (fun n ↦ hm₀.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (by positivity))) (fun n ↦ ?_) hlim
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 ((n : ℝ) + 1) (by positivity))
  have he (ξ : V) : e ξ = ((n : ℝ) + 1) • ξ := by simp [e, Units.smul_def]
  simpa only [he, add_zero] using h.comp_affine e 0

end TauCeti
