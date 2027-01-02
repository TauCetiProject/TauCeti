/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval.Basic
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic

/-!
# Hilbert bounds from randomized frequency projections

An upper Littlewood–Paley estimate bounds each of its frequency projections with the same
constant: contraction of the independent phases keeps just the selected term. If one band is
a nondegenerate bounded interval, the Hilbert multiplier consequently has bound twice the
Littlewood–Paley constant.

The hypothesis may concern just one fixed finite family of bands containing such an interval.
Neither disjointness nor a covering condition is needed. Thus the result applies to both
homogeneous dyadic bands and decompositions with a single low-frequency interval. Bands may
be changed on Lebesgue null sets, so open and half-open endpoint conventions agree.

Randomization is expressed by `steinhausMoment`, with one independent uniform phase per band.
The estimates are on the full inverse Fourier core, without assuming that any projected
input already belongs to `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.3 (the converse Littlewood–Paley estimate).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} {C : ℝ≥0} {n : ℕ} {bands : Fin n → Set ℝ}

/-- An upper randomized projection estimate bounds any interval band with the same constant.
It suffices to estimate the full random sum for one fixed finite collection of bands.
The selected band may agree with the half-open interval only almost everywhere. -/
theorem fourierMultiplierBound_intervalProjection_of_randomized_projection_bound
    (hp : 1 ≤ p) {i : Fin n} {a b : ℝ}
    (hband : bands i =ᵐ[volume] Ico a b)
    (h : ∀ g : ℝ → X, Integrable g → MemLp (𝓕⁻ g) (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ steinhausMoment p
        (fun j ↦ 𝓕⁻ ((bands j).indicator g) x)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (𝓕⁻ g) (ENNReal.ofReal p) volume) :
    FourierMultiplierBound (ENNReal.ofReal p) (intervalProjectionSymbol X a b) C := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  apply FourierMultiplierBound.of_eLpNorm_le hp0 (isFourierSymbol_intervalProjectionSymbol a b)
  intro g hg hgp
  have heq : (fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) =ᵐ[volume]
      (bands i).indicator g := by
    filter_upwards [hband.trans Ioo_ae_eq_Ico.symm] with ξ hξ
    simp only [intervalProjectionSymbol_apply]
    split_ifs <;> simp_all
  have hint := (isFourierSymbol_intervalProjectionSymbol (X := X) a b).integrable_apply hg
  have hcont := hint.continuous_fourierInv
  calc
    _ ≤ eLpNorm (fun x ↦ steinhausMoment p
        (fun j ↦ 𝓕⁻ ((bands j).indicator g) x)) (ENNReal.ofReal p) volume := by
      apply eLpNorm_mono_real hcont.aestronglyMeasurable
      intro x
      rw [Real.fourierInv_congr_ae heq]
      exact norm_le_steinhausMoment hp (fun j ↦ 𝓕⁻ ((bands j).indicator g) x) i
    _ ≤ _ := h g hg hgp

/-- An upper Littlewood–Paley projection estimate with constant `C` forces a Hilbert
multiplier bound `2 C`, as soon as one of its bands is a nondegenerate bounded interval.
The estimate can be assumed on a single finite collection, so it also follows from uniform
estimates over arbitrary finite subfamilies of a frequency decomposition. -/
theorem fourierMultiplierBound_hilbert_of_randomized_projection_bound
    (hp : 1 ≤ p) {i : Fin n} {a b : ℝ} (hab : a < b)
    (hband : bands i =ᵐ[volume] Ico a b)
    (h : ∀ g : ℝ → X, Integrable g → MemLp (𝓕⁻ g) (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ steinhausMoment p
        (fun j ↦ 𝓕⁻ ((bands j).indicator g) x)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (𝓕⁻ g) (ENNReal.ofReal p) volume) :
    FourierMultiplierBound (ENNReal.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (2 * C) := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hproj :=
    fourierMultiplierBound_intervalProjection_of_randomized_projection_bound hp hband h
  simpa only [two_mul] using hproj.hilbert_of_intervalProjection hp' hab

end TauCeti
