/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Restriction of a determinantal point process

The points of a determinantal point process that fall in a measurable set `D` form a determinantal
point process with the same kernel, with respect to the reference measure restricted to `D`.
Indeed, the count of the restricted process on a bounded window `B` is the count of the original
process on `B ∩ D`, which is again a bounded window, and the restriction of `μⁿ` to `Dⁿ` is the
`n`-th power of the restriction of `μ` to `D`. No finiteness of the reference measure is needed.

## Main results

* `TauCeti.IsDeterminantal.restrict`: the restriction of a determinantal point process to a
  measurable set.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, Remark 4.2.5, p. 52.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Lemma 5.1.5, p. 229.
-/

public section

open MeasureTheory Set

namespace TauCeti.IsDeterminantal

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- **Restriction of a determinantal point process** (Hough–Krishnapur–Peres–Virág, Remark 4.2.5;
Baccelli–Błaszczyszyn–Karray, Lemma 5.1.5). The restriction of a determinantal point process to a
measurable set `D` is determinantal with the same kernel with respect to the restriction of the
reference measure to `D`. -/
theorem restrict (h : IsDeterminantal P N K μ) {D : Set S} (hD : MeasurableSet D) :
    IsDeterminantal P (fun ω ↦ (N ω).restrict D) K (μ.restrict D) where
  measurable := (PointMeasure.measurable_restrict hD).comp h.measurable
  measurable_kernel := h.measurable_kernel
  ae_det_nonneg n := by
    rw [← Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hD]
    exact ae_restrict_of_ae (h.ae_det_nonneg n)
  lintegral_factorialCountMoment B c hB hBc hd := by
    simp_rw [PointMeasure.factorialCountMoment_restrict _ _ hB]
    rw [h.lintegral_factorialCountMoment (fun j ↦ B j ∩ D) c (fun j ↦ (hB j).inter hD)
        (fun j ↦ (hBc j).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
        fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left,
      ← Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hD,
      Measure.restrict_restrict (.univ_pi fun i ↦ hB (c i)), pi_inter_distrib]

end TauCeti.IsDeterminantal
