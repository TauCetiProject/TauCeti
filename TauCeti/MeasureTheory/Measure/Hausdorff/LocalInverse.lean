/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Local finiteness of Hausdorff measure under a map with a Lipschitz local inverse

Let `f : X → Y` be continuous at `x` and have near `x` a left inverse `g` that is Lipschitz on a
neighbourhood `t` of `f x`, as a local diffeomorphism does. Then the points of `f⁻¹(Z)` near `x` are
images under `g` of points of `Z ∩ t`, and a Lipschitz map does not increase the `d`-dimensional
Hausdorff measure by more than a constant factor. So if `μH[d] (Z ∩ t)` is finite, `f⁻¹(Z)` has
finite `μH[d]` near `x`: local finiteness of the Hausdorff measure of a set can be read in any
bi-Lipschitz coordinates. No measurability of `Z` is needed.

## Main results

* `LipschitzOnWith.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`: the preimage of a set of
  finite Hausdorff measure under a map with a Lipschitz local left inverse has finite Hausdorff
  measure near the point.
-/

public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal Topology

/-- **Hausdorff measure of a preimage under a map with a Lipschitz local inverse.** Let `f` be
continuous at `x`, and let `g`, Lipschitz on a neighbourhood `t` of `f x`, be a left inverse of `f`
near `x`. If `Z ∩ t` has finite `d`-dimensional Hausdorff measure, `d ≥ 0`, then so does the part of
`f⁻¹(Z)` in some neighbourhood of `x`. -/
theorem LipschitzOnWith.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {g : Y → X} {x : X} {t Z : Set Y} {d : ℝ}
    (hg : LipschitzOnWith K g t) (ht : t ∈ 𝓝 (f x)) (hf : ContinuousAt f x)
    (hgf : ∀ᶠ x' in 𝓝 x, g (f x') = x') (hd : 0 ≤ d) (hZ : μH[d] (Z ∩ t) ≠ ⊤) :
    ∃ U ∈ 𝓝 x, μH[d] (f ⁻¹' Z ∩ U) ≠ ⊤ := by
  refine ⟨_, inter_mem (hf ht) hgf, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top) hZ)
    ((measure_mono fun x' hx' ↦ ?_).trans
      ((hg.mono inter_subset_right).hausdorffMeasure_image_le hd))⟩
  exact ⟨f x', ⟨hx'.1, hx'.2.1⟩, hx'.2.2⟩
