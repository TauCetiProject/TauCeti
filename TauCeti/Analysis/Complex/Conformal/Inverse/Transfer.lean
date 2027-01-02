/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic

/-!
# Uniform transfer from small radii

This file supplies the radius bookkeeping and radial proximity transfer of
`ConformalMappingPartII` §9.5. For `0 < r < 1`, put
`transferRadius r = max r (1/4)` and `outerRadius r = (1 + r)/2`. Then
`1/4 ≤ transferRadius r`, `r ≤ transferRadius r`, `transferRadius r < outerRadius r`,
`outerRadius r < 1`, and `(1 - r)/4 ≤ outerRadius r - transferRadius r`.

If `g : ℂ → ℂ` is holomorphic on the unit disc `ball 0 1`, the disc-local radial monotonicity
of holomorphic proximity (`DifferentiableOn.proximity_top_mono`) gives
`ValueDistribution.proximity g ⊤ r ≤ ValueDistribution.proximity g ⊤ (transferRadius r)` and
`≤ ValueDistribution.proximity g ⊤ (outerRadius r)`. Thus the log-derivative bound at the larger
radius `transferRadius r` can be used uniformly, removing the `1/r` singularity at small `r`.

## Main definitions and results

* `TauCeti.transferRadius`, `TauCeti.outerRadius`: the two radii used for the transfer.
* `TauCeti.quarter_le_transferRadius`, `TauCeti.le_transferRadius`,
  `TauCeti.transferRadius_lt_one`, `TauCeti.transferRadius_lt_outerRadius`,
  `TauCeti.outerRadius_lt_one`, `TauCeti.outerRadius_sub_transferRadius_ge`: the radius bounds.
* `TauCeti.proximity_le_transferRadius`, `TauCeti.proximity_le_outerRadius`: radial monotonicity
  of `ValueDistribution.proximity g ⊤` for holomorphic `g` on the unit disc.
-/

public section

noncomputable section

open Complex Metric
open scoped Topology

namespace TauCeti

/-- The larger radius used to transfer small-radius estimates: `max r (1/4)`. -/
def transferRadius (r : ℝ) : ℝ :=
  max r (1 / 4)

/-- The intermediate outer radius `(1 + r) / 2`. -/
def outerRadius (r : ℝ) : ℝ :=
  (1 + r) / 2

/-- The transfer radius is at least `1/4`. -/
theorem quarter_le_transferRadius (r : ℝ) : (1 / 4 : ℝ) ≤ transferRadius r :=
  le_max_right _ _

/-- The transfer radius is at least `r`. -/
theorem le_transferRadius (r : ℝ) : r ≤ transferRadius r :=
  le_max_left _ _

/-- The transfer radius lies below `1` when `r < 1`. -/
theorem transferRadius_lt_one {r : ℝ} (hr : r < 1) : transferRadius r < 1 :=
  max_lt hr (by norm_num)

/-- The transfer radius is strictly below the outer radius for `0 ≤ r < 1`. -/
theorem transferRadius_lt_outerRadius {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    transferRadius r < outerRadius r := by
  rw [transferRadius, outerRadius]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- The outer radius lies below `1` when `r < 1`. -/
theorem outerRadius_lt_one {r : ℝ} (hr : r < 1) : outerRadius r < 1 := by
  rw [outerRadius]
  linarith

/-- The gap between the outer and transfer radii is at least `(1 - r)/4` for `0 ≤ r ≤ 1`. -/
theorem outerRadius_sub_transferRadius_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) / 4 ≤ outerRadius r - transferRadius r := by
  rw [transferRadius, outerRadius]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- **Radial proximity transfer.** If `g` is holomorphic on the unit disc and `0 ≤ r < 1`,
then the proximity at `r` is at most the proximity at `transferRadius r = max r (1/4)`. -/
theorem proximity_le_transferRadius {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ValueDistribution.proximity g ⊤ r ≤
      ValueDistribution.proximity g ⊤ (transferRadius r) :=
  hg.proximity_top_mono hr0 (le_transferRadius r) (transferRadius_lt_one hr1)

/-- **Radial proximity transfer to the outer radius.** If `g` is holomorphic on the unit disc and
`0 ≤ r < 1`, then the proximity at `r` is at most the proximity at `outerRadius r = (1 + r)/2`. -/
theorem proximity_le_outerRadius {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ValueDistribution.proximity g ⊤ r ≤
      ValueDistribution.proximity g ⊤ (outerRadius r) := by
  have hρ0 : (0 : ℝ) ≤ transferRadius r :=
    (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (quarter_le_transferRadius r)
  exact (proximity_le_transferRadius hg hr0 hr1).trans
    (hg.proximity_top_mono hρ0
      (le_of_lt (transferRadius_lt_outerRadius hr0 hr1))
      (outerRadius_lt_one hr1))

end TauCeti
