/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
-- Proof-only: `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction` and
-- `TauCeti.lintegral_le_measure_univ_mul_maximalFunction`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
-- Proof-only: additive Haar measures on finite-dimensional real spaces are negation-invariant.
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Nontangential bounds for radially decreasing kernels

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `k : E → G` be a kernel dominated almost everywhere by a radially nonincreasing
profile `ρ : ℝ → ℝ≥0∞` on `[0, ∞)`, meaning `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere. For the dilated
kernel `k_ε z = (ε ^ n)⁻¹ • k (ε⁻¹ • z)` (`ε > 0`), any function `f : E → F` such that
`z ↦ ‖f z‖ₑ` is `μ`-a.e. measurable, and any aperture `α : ℝ`, this file extends the radial
maximal bound of `TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel` to the
nontangential cone `dist y x ≤ α * ε`:

`∫⁻ z, ‖k_ε z‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`

(`AntitoneOn.lintegral_eNorm_dilation_mul_le_of_dist_le`), where `M f` is the centred maximal
function `TauCeti.maximalFunction`. Finiteness of the shifted-profile constant
`∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ` is established in `TauCeti.MeasureTheory.Integral.Radial.Shift`.

## Main declarations

* `AntitoneOn.lintegral_eNorm_dilation_mul_le_of_dist_le`: nontangential `lintegral` bound for
  dilated kernels in the cone `dist y x ≤ α * ε`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace AntitoneOn

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}
  [ENorm F] [ENorm G] [SMul ℝ G] [ENormSMulClass ℝ G] {f : E → F} {k : E → G}

/-- **Nontangential bound for dilated kernels with a radially decreasing majorant.** If `ρ` is
nonincreasing on `[0, ∞)`, `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, and `z ↦ ‖f z‖ₑ` is `μ`-a.e.
measurable, then for every `ε > 0`, every `α : ℝ`, and every `y` with `dist y x ≤ α * ε`,

`∫⁻ z, ‖(ε ^ n)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`,

where `n = finrank ℝ E`. -/
theorem lintegral_eNorm_dilation_mul_le_of_dist_le (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖) (hf : AEMeasurable (fun z => ‖f z‖ₑ) μ)
    {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * TauCeti.maximalFunction μ f x := by
  -- Handle the infinite-mass case first so the translated kernel is a.e. finite.
  by_cases hmass : ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ = ∞
  · rw [hmass]
    by_cases hM : TauCeti.maximalFunction μ f x = 0
    · have hf0 : ∀ᵐ z ∂μ, ‖f z‖ₑ = 0 :=
        (lintegral_eq_zero_iff' hf).1 <| le_antisymm
          ((TauCeti.lintegral_le_measure_univ_mul_maximalFunction x).trans (by simp [hM]))
          zero_le
      have hf0' : ∀ᵐ z ∂μ, ‖f (y - z)‖ₑ = 0 := by
        simpa [sub_eq_add_neg] using
          ((measurePreserving_add_left μ y).comp
            (Measure.measurePreserving_neg μ)).quasiMeasurePreserving.ae hf0
      rw [lintegral_congr_ae (g := fun _ => 0) (hf0'.mono fun _ hz => by simp [hz]), lintegral_zero]
      exact zero_le
    · rw [ENNReal.top_mul hM]; exact le_top
  have hρ'_anti : Antitone (fun s => ρ (max (s - α) 0)) := fun _ _ hab =>
    hρ (le_max_right _ _) (le_max_right _ _) (by gcongr)
  have hk' : ∀ᵐ u ∂μ, ‖k (ε⁻¹ • (y - x) + u)‖ₑ ≤ ρ (max (‖u‖ - α) 0) := by
    filter_upwards [(measurePreserving_add_left μ (ε⁻¹ • (y - x))).quasiMeasurePreserving.ae hk]
      with u hu
    refine hu.trans (hρ (le_max_right _ _) (norm_nonneg _) (max_le ?_ (norm_nonneg _)))
    have h1 : ‖ε⁻¹ • (y - x)‖ ≤ α := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_le_iff₀ hε, ← dist_eq_norm]
      linarith
    have h2 := norm_add_le (ε⁻¹ • (y - x) + u) (-(ε⁻¹ • (y - x)))
    simp only [add_neg_cancel_comm, norm_neg] at h2
    linarith
  have hfin : ∀ᵐ u ∂μ, ‖k (ε⁻¹ • (y - x) + u)‖ₑ ≠ ∞ := by
    filter_upwards [hk', ae_lt_top (hρ'_anti.measurable.comp measurable_norm) hmass] with u hu hlt
    exact (hu.trans_lt hlt).ne
  -- Reduce to a real-valued translated kernel and apply the radial dilation bound.
  set k₀ : E → ℝ := fun u => ‖k (ε⁻¹ • (y - x) + u)‖ₑ.toReal
  have hk₀ : ∀ᵐ u ∂μ, ‖k₀ u‖ₑ ≤ ρ (max (‖u‖ - α) 0) := by
    filter_upwards [hk'] with u hu
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans hu
  have hshift : ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ =
      ∫⁻ w, ‖(ε ^ finrank ℝ E)⁻¹ • k₀ (ε⁻¹ • w)‖ₑ * ‖f (x - w)‖ₑ ∂μ := by
    rw [← lintegral_add_left_eq_self
      (fun z => ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ) (y - x)]
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')).ae hfin]
      with w hw
    rw [smul_add, eNorm_smul, eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw]
    congr 3; abel_nf
  rw [hshift]
  exact TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction
    (hρ'_anti.antitoneOn _) hk₀ hf x hε

end AntitoneOn
