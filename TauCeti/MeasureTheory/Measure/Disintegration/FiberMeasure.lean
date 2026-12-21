/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Measure.FiberMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

/-!
# Measures below the fiber measure of a continuous disintegration

Let `π : X → B` be a map, `μ` a measure on `X`, `ν` a measure on `B` and `b ∈ B`. The relation
`TauCeti.IsLeFiberMeasure μ ν π b l` says that `l` is at most the fiber measure `dμ / dν` over `b`
without constructing fiber measures. Throughout, `X` is a locally compact, `σ`-compact,
pseudometrizable space whose open sets are measurable. Suppose that fiber measures `𝔪 t` exist
near `b`: for every compactly supported continuous `f : X → ℝ≥0`,
`∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν` for all open sets `S` contained in
some neighborhood of `b`, and `t ↦ ∫⁻ x, f x ∂𝔪 t` is continuous at `b`. If moreover `𝔪 b` is
outer regular, the open sets of `B` are measurable, and `ν` is positive on nonempty open sets and
finite on some neighborhood of `b`, then a measure `l` is below the fiber measure over `b` exactly
when `l ≤ 𝔪 b`. The two directions use one inequality of the disintegration identity and one
half of the continuity each:

* `≤` with upper semicontinuity at `b` makes `l` at most `𝔪 b` on compactly supported continuous
  tests, and these determine the comparison when `𝔪 b` is outer regular, whatever `l` is
  (`TauCeti.measure_le_of_lintegral_le_on_compactlySupported`);
* `≥` with lower semicontinuity at `b` bounds the tests below a lower semicontinuous integrand
  through `LowerSemicontinuousAt.le_of_setLIntegral_le`, which needs `ν` positive on nonempty
  open sets and finite near `b`.

This is the pointwise comparison companion of
`TauCeti.eq_of_continuous_lintegral_of_disintegration`. For a measurable `π`, the integration
formula over `B × X` assumed there gives the identity used here over measurable, in particular
open, subsets of the base (`TauCeti.setLIntegral_preimage_eq_of_disintegration`). For
finite-dimensional real vector spaces with Lebesgue measures and fiber measures finite on compact
sets, every class assumption below holds by instances.

## Main results

* `TauCeti.IsLeFiberMeasure.le_of_disintegration`: a measure below the fiber measure is at most
  the fiber measure `𝔪 b` of a disintegration upper semicontinuous at `b`.
* `TauCeti.isLeFiberMeasure_of_le_of_disintegration`: conversely, every `l ≤ 𝔪 b` is below the
  fiber measure of a disintegration lower semicontinuous at `b`.
* `TauCeti.isLeFiberMeasure_iff_le_of_disintegration`: the resulting characterization.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6 (fiber measures).
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, whose relation `New.LeFibreMeasure` is the one
  compared with fiber measures here.
-/

public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {μ l : Measure X}
  {ν : Measure B} {π : X → B} {b : B} {𝔪 : B → Measure X}
  [TopologicalSpace X] [TopologicalSpace B] [PseudoMetrizableSpace X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [OpensMeasurableSpace X]

/-- Let `X` be locally compact, `σ`-compact and pseudometrizable with measurable open sets. Let
`t ↦ ∫⁻ x, f x ∂𝔪 t` be upper semicontinuous at `b` for every compactly supported continuous
`f : X → ℝ≥0`, with `∫⁻ x in π ⁻¹' S, f x ∂μ ≤ ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν` for all open sets
`S` contained in some neighborhood of `b`. If `𝔪 b` is outer regular and `l` is below the fiber
measure `dμ / dν` of `π` over `b`, then `l ≤ 𝔪 b`. No assumption on `ν` or on `l` is needed. -/
theorem IsLeFiberMeasure.le_of_disintegration [(𝔪 b).OuterRegular]
    (hl : IsLeFiberMeasure μ ν π b l)
    (h_usc : ∀ f : C_c(X, ℝ≥0), UpperSemicontinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ x in π ⁻¹' S, f x ∂μ ≤ ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν) :
    l ≤ 𝔪 b := by
  refine measure_le_of_lintegral_le_on_compactlySupported fun f ↦
    le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hf : LowerSemicontinuous fun x ↦ (f x : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp f.continuous).lowerSemicontinuous
  refine hl.lintegral_le hf ?_
  filter_upwards [h_dis f, eventually_smallSets_subset.2 (h_usc f c hc)]
    with S hS hS_lt hS_open
  calc
    ∫⁻ x in π ⁻¹' S, f x ∂μ ≤ ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν := hS hS_open
    _ ≤ ∫⁻ _ in S, c ∂ν := setLIntegral_mono measurable_const fun t ht ↦ (hS_lt ht).le
    _ = c * ν S := setLIntegral_const S c

/-- Let `X` be locally compact, `σ`-compact and pseudometrizable with measurable open sets, let
the open sets of `B` be measurable, and let `ν` be positive on nonempty open sets and finite on
some neighborhood of `b`. Let `t ↦ ∫⁻ x, f x ∂𝔪 t` be lower semicontinuous at `b` for every
compactly supported continuous `f : X → ℝ≥0`, with
`∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν ≤ ∫⁻ x in π ⁻¹' S, f x ∂μ` for all open sets `S` contained in some
neighborhood of `b`. Then every measure `l ≤ 𝔪 b` is below the fiber measure `dμ / dν` of `π`
over `b`. -/
theorem isLeFiberMeasure_of_le_of_disintegration [OpensMeasurableSpace B] [ν.IsOpenPosMeasure]
    (hν : ν.FiniteAtFilter (𝓝 b))
    (h_lsc : ∀ f : C_c(X, ℝ≥0), LowerSemicontinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν ≤ ∫⁻ x in π ⁻¹' S, f x ∂μ)
    (hl : l ≤ 𝔪 b) :
    IsLeFiberMeasure μ ν π b l := by
  refine isLeFiberMeasure_iff.2 fun K hK C hC ↦ ?_
  rw [hK.lintegral_eq_iSup_lintegral_compactlySupported]
  refine iSup₂_le fun f hf ↦ (lintegral_mono' hl le_rfl).trans ?_
  refine (h_lsc f).le_of_setLIntegral_le hν ?_
  filter_upwards [h_dis f, hC] with S hS hS_C hS_open
  exact (hS hS_open).trans ((lintegral_mono fun x ↦ hf x).trans (hS_C hS_open))

/-- Fiber measures that disintegrate `μ` against `ν` near `b` and depend continuously on the
point at `b` characterize the relation `IsLeFiberMeasure`. Let `X` be locally compact,
`σ`-compact and pseudometrizable with measurable open sets, let the open sets of `B` be
measurable, let `ν` be positive on nonempty open sets and finite on some neighborhood of `b`, and
let `𝔪 b` be outer regular. Then a measure `l` is below the fiber measure `dμ / dν` of `π` over
`b` if and only if `l ≤ 𝔪 b`. -/
theorem isLeFiberMeasure_iff_le_of_disintegration [OpensMeasurableSpace B] [ν.IsOpenPosMeasure]
    [(𝔪 b).OuterRegular] (hν : ν.FiniteAtFilter (𝓝 b))
    (h_cont : ∀ f : C_c(X, ℝ≥0), ContinuousAt (fun t ↦ ∫⁻ x, f x ∂𝔪 t) b)
    (h_dis : ∀ f : C_c(X, ℝ≥0), ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S →
      ∫⁻ x in π ⁻¹' S, f x ∂μ = ∫⁻ t in S, ∫⁻ x, f x ∂𝔪 t ∂ν) :
    IsLeFiberMeasure μ ν π b l ↔ l ≤ 𝔪 b :=
  ⟨fun hl ↦ hl.le_of_disintegration (fun f ↦ (h_cont f).upperSemicontinuousAt)
      fun f ↦ (h_dis f).mono fun _ hS h ↦ (hS h).le,
    isLeFiberMeasure_of_le_of_disintegration hν (fun f ↦ (h_cont f).lowerSemicontinuousAt)
      fun f ↦ (h_dis f).mono fun _ hS h ↦ (hS h).ge⟩

end TauCeti
