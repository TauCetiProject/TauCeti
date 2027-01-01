/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Measures

import TauCeti.MeasureTheory.Measure.Tight.Coercive

/-!
# Tightness of the Chafaï approximating measures

This file proves the tightness input for the Prokhorov extraction step in Bernstein's theorem.
For a completely monotone function `f`, the rescaled Chafaï measures have uniformly bounded
first moment:

`∫⁻ p, p ∂(chafaiRescaled f n) ≤ -f'(0)`.

Since the intervals `[0, R]` are compact in `ℝ≥0`, a uniform bound on the first moments implies that
the whole family is tight (`TauCeti.isTightMeasureSet_of_lintegral_le`).

## Main declarations

* `TauCeti.isTightMeasureSet_range_chafaiRescaled`: the rescaled Chafaï measures form a tight
  family.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012), Ch. 1.
* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}

/-- The family of all rescaled Chafaï approximating measures of a completely monotone function
is tight. Equivalently, for every positive error tolerance there is a compact interval
`[0, R] ⊆ ℝ≥0` whose complement has at most that much mass for every approximation order. -/
theorem isTightMeasureSet_range_chafaiRescaled (hcm : IsCompletelyMonotone f) :
    IsTightMeasureSet (range (chafaiRescaled f)) := by
  refine isTightMeasureSet_of_lintegral_le (V := fun p : ℝ≥0 ↦ ENNReal.ofReal p)
    (fun r ↦ ⟨Icc 0 r, isCompact_Icc, measurableSet_Icc, fun p hp ↦ ⟨zero_le, ?_⟩⟩)
    (ENNReal.ofReal_ne_top (r := -derivWithin f (Ici 0) 0)) ?_
  · simpa using hp
  · rintro _ ⟨n, rfl⟩
    exact chafaiRescaled_lintegral_coe_le f hcm n

end TauCeti

end
