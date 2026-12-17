/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LusinN.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Lusin's property (N) for normalized Hausdorff measure

A locally Lipschitz map preserves null sets of each dimension. Only the null subset
needs to be separable, which follows from finiteness of its Hausdorff measure.
-/

public section

open MeasureTheory MeasureTheory.Measure Set TauCeti

/-- A locally Lipschitz map has property (N) for normalized Hausdorff measure of
dimension `d`, even if the ambient space is not separable. -/
theorem LocallyLipschitzOn.hasLusinN_euclideanHausdorffMeasure {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn s f) (d : ℕ) : HasLusinN f s μHE[d] μHE[d] := by
  refine hasLusinN_def.mpr fun t hts ht0 ↦ ?_
  obtain ⟨U, _, _, hcov, hLip⟩ := (hf.mono hts).exists_open_cover_lipschitzOnWith
    (isSeparable_of_hausdorffMeasure_ne_top
      ((euclideanHausdorffMeasure_eq_zero_iff.mp ht0).trans_ne ENNReal.zero_ne_top))
  rw [← inter_eq_left.2 hcov, inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp <|
    ((hLip n).euclideanHausdorffMeasure_image_le d).trans_eq
      (by rw [measure_mono_null inter_subset_left ht0, mul_zero])
