/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Weighted radial power tails

In the finite-`p` radial model with decay `r ^ (-t)` and weight exponent `δ`,
the weight and the radial volume density cancel the dimension-dependent powers of `r`.
The resulting tail is governed by Mathlib's `integrableOn_Ioi_rpow_iff`.
The theorem `TauCeti.PositiveMass.weightedRadialPowerTailIntegrable_iff` identifies its strict
weight threshold, without defining weighted spaces on a manifold.
-/

public section

open MeasureTheory Set

namespace TauCeti.PositiveMass

/-- For `0 < p`, the weighted radial power density on `Ioi 1` is integrable exactly when
`-t < δ`. At equality the density on this ray is `r ^ (-1 : ℝ)`, which is not integrable. -/
theorem weightedRadialPowerTailIntegrable_iff {p : ℝ} (hp : 0 < p) (t δ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (-p * (t + δ) - 1)) (Ioi 1) ↔ -t < δ := by
  have hExponent : -p * (t + δ) - 1 < -1 ↔ -t < δ := by
    rw [sub_lt_iff_lt_add, neg_add_cancel, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hp]
    simpa only [sub_neg_eq_add, add_comm δ t] using (sub_pos (a := δ) (b := -t))
  exact (integrableOn_Ioi_rpow_iff zero_lt_one).trans hExponent

end TauCeti.PositiveMass
