/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
-- Proof-only: the dilation law `MeasureTheory.Measure.lintegral_comp_inv_smul`.
import TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Shifted radial profiles

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `ρ : ℝ → ℝ≥0∞` be nonincreasing on `[0, ∞)`. For any shift `α : ℝ`, this file bounds
the mass of the shifted radial profile `z ↦ ρ (max (‖z‖ - α) 0)` by

`∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≤ ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`

(`AntitoneOn.lintegral_comp_max_sub_zero_le`), splitting the integral over `closedBall 0 (2 * α)`
and its complement, where `‖(2 : ℝ)⁻¹ • z‖ ≤ max (‖z‖ - α) 0` and dilation scaling
(`MeasureTheory.Measure.lintegral_comp_inv_smul`) introduces the factor `2ⁿ`. Consequently, the
shifted profile has finite mass whenever `ρ 0 ≠ ∞` and `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`
(`AntitoneOn.lintegral_comp_max_sub_zero_ne_top`).

## Main declarations

* `AntitoneOn.lintegral_comp_max_sub_zero_le`: mass bound for `z ↦ ρ (max (‖z‖ - α) 0)`.
* `AntitoneOn.lintegral_comp_max_sub_zero_ne_top`: finiteness of the shifted profile mass when
  `ρ 0 ≠ ∞` and `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`.
* `TauCeti.antitoneOn_ofReal_one_add_rpow_neg`: `s ↦ ENNReal.ofReal ((1 + s) ^ (-r))` is
  antitone on `[0, ∞)` for `0 ≤ r`.
* `TauCeti.lintegral_ofReal_one_add_max_sub_zero_rpow_ne_top`: the shifted profile mass of
  `(1 + s) ^ (-r)` is finite for `finrank ℝ E < r`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace AntitoneOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

/-- **Mass bound for a shifted radial profile.** For a profile `ρ` that is nonincreasing on
`[0, ∞)` and any `α : ℝ`, the integral of `z ↦ ρ (max (‖z‖ - α) 0)` is at most
`ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`, where `n = finrank ℝ E`. -/
theorem lintegral_comp_max_sub_zero_le (hρ : AntitoneOn ρ (Ici 0)) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≤
      ρ 0 * μ (closedBall (0 : E) (2 * α)) +
        ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
  rw [← lintegral_add_compl (μ := μ) (fun z => ρ (max (‖z‖ - α) 0))
    (measurableSet_closedBall (x := (0 : E)) (ε := 2 * α))]
  refine add_le_add ?_ ?_
  · calc ∫⁻ z in closedBall (0 : E) (2 * α), ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ _ in closedBall (0 : E) (2 * α), ρ 0 ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun _ _ =>
            hρ le_rfl (le_max_right _ _) (le_max_right _ _)
      _ = ρ 0 * μ (closedBall (0 : E) (2 * α)) := setLIntegral_const _ _
  · have hout : ∀ z ∈ (closedBall (0 : E) (2 * α))ᶜ,
        ρ (max (‖z‖ - α) 0) ≤ ρ ‖(2 : ℝ)⁻¹ • z‖ := by
      intro z hz
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
      have hhalf : ‖(2 : ℝ)⁻¹ • z‖ ≤ max (‖z‖ - α) 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_trans (by linarith) (le_max_left _ _)
      exact hρ (norm_nonneg _) (le_max_right _ _) hhalf
    calc ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ :=
          setLIntegral_mono' measurableSet_closedBall.compl hout
      _ ≤ ∫⁻ z, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal |(2 : ℝ) ^ finrank ℝ E| * ∫⁻ z, ρ ‖z‖ ∂μ :=
          Measure.lintegral_comp_inv_smul μ (fun z => ρ ‖z‖) two_ne_zero
      _ = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
          rw [abs_of_pos (by positivity)]

/-- **Finiteness of the shifted radial profile.** If `ρ` is nonincreasing on `[0, ∞)` with
`ρ 0 ≠ ∞` and finite mass `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`, then the shifted profile
`z ↦ ρ (max (‖z‖ - α) 0)` also has finite mass for every `α : ℝ`. -/
theorem lintegral_comp_max_sub_zero_ne_top (hρ : AntitoneOn ρ (Ici 0)) (hρ0 : ρ 0 ≠ ∞)
    (hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hρ0 (isCompact_closedBall (0 : E) (2 * α)).measure_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass⟩)
    (hρ.lintegral_comp_max_sub_zero_le α)

end AntitoneOn

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `0 ≤ r`, the profile `s ↦ ENNReal.ofReal ((1 + s) ^ (-r))` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ofReal_one_add_rpow_neg {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun s : ℝ ↦ ENNReal.ofReal ((1 + s) ^ (-r))) (Ici 0) :=
  fun a ha b _ hab ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (by linarith [Set.mem_Ici.1 ha]) (by linarith) (neg_nonpos.2 hr))

/-- For `r` larger than `finrank ℝ E`, the shifted profile
`z ↦ ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-r))` has finite mass for every `α : ℝ`. -/
theorem lintegral_ofReal_one_add_max_sub_zero_rpow_ne_top {r : ℝ} (hr : (finrank ℝ E : ℝ) < r)
    (α : ℝ) : ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-r)) ∂μ ≠ ∞ :=
  (antitoneOn_ofReal_one_add_rpow_neg ((Nat.cast_nonneg _).trans hr.le))
    |>.lintegral_comp_max_sub_zero_ne_top ENNReal.ofReal_ne_top
      (finite_integral_one_add_norm (μ := μ) hr).ne α

end TauCeti
