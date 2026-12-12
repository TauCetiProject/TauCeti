/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Topology.Semicontinuity.CompactlySupported

/-!
# Lower integrals of lower semicontinuous functions through compactly supported tests

On a locally compact, `σ`-compact, pseudometrizable space with measurable open sets, the lower
integral of a lower semicontinuous `f : X → ℝ≥0∞` against any measure is the supremum of the
integrals of the compactly supported continuous `ℝ≥0`-valued functions below `f`. No regularity
of the measure is needed: `f` is the supremum of an increasing sequence of such functions, and
the monotone convergence theorem applies.

Consequently a measure `l` is at most an outer regular measure `m` as soon as
`∫⁻ f ∂l ≤ ∫⁻ f ∂m` for every `f ∈ C_c(X, ℝ≥0)`; again `l` is arbitrary.

## Main results

* `LowerSemicontinuous.lintegral_eq_iSup_lintegral_compactlySupported`: the integral of a lower
  semicontinuous function is the supremum of the integrals of compactly supported continuous
  functions below it.
* `TauCeti.measure_le_of_lintegral_le_on_compactlySupported`: comparison of measures
  through compactly supported continuous tests, for an outer regular larger measure.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- On a locally compact, `σ`-compact, pseudometrizable space, the lower integral of a lower
semicontinuous `f : X → ℝ≥0∞` against an arbitrary measure is the supremum of the integrals of
the compactly supported continuous functions `g ≤ f`. -/
theorem LowerSemicontinuous.lintegral_eq_iSup_lintegral_compactlySupported {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (μ : Measure X) :
    ∫⁻ x, f x ∂μ = ⨆ (g : C_c(X, ℝ≥0)) (_ : ∀ x, (g x : ℝ≥0∞) ≤ f x), ∫⁻ x, g x ∂μ := by
  refine le_antisymm ?_ (iSup₂_le fun g hg ↦ lintegral_mono hg)
  obtain ⟨g, hg_mono, hg_sup⟩ := hf.exists_compactlySupported_monotone_iSup_eq
  have hg_le (n : ℕ) (x : X) : (g n x : ℝ≥0∞) ≤ f x :=
    hg_sup x ▸ le_iSup (fun n ↦ (g n x : ℝ≥0∞)) n
  calc
    ∫⁻ x, f x ∂μ = ⨆ n, ∫⁻ x, g n x ∂μ := by
      simp_rw [← hg_sup]
      exact lintegral_iSup (fun n ↦ (g n).continuous.measurable.coe_nnreal_ennreal)
        fun m n hmn x ↦ ENNReal.coe_le_coe.2 (hg_mono hmn x)
    _ ≤ _ := iSup_le fun n ↦ le_iSup₂_of_le (g n) (hg_le n) le_rfl

/-- On a locally compact, `σ`-compact, pseudometrizable space, if `∫⁻ f ∂l ≤ ∫⁻ f ∂m` for every
compactly supported continuous `f : X → ℝ≥0` and `m` is outer regular, then `l ≤ m`. The
measure `l` is arbitrary. -/
theorem TauCeti.measure_le_of_lintegral_le_on_compactlySupported {l m : Measure X}
    [m.OuterRegular] (h : ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂l ≤ ∫⁻ x, f x ∂m) : l ≤ m := by
  refine Measure.le_iff'.2 fun A ↦ ?_
  rw [A.measure_eq_iInf_isOpen m]
  refine le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans ?_
  have hU_lsc : LowerSemicontinuous (U.indicator (1 : X → ℝ≥0∞)) :=
    hU.lowerSemicontinuous_indicator zero_le_one
  rw [← lintegral_indicator_one hU.measurableSet,
    hU_lsc.lintegral_eq_iSup_lintegral_compactlySupported]
  exact iSup₂_le fun f hf ↦ (h f).trans <| (lintegral_mono hf).trans_eq <|
    lintegral_indicator_one hU.measurableSet
