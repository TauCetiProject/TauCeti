/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intervals as translates of symmetric intervals

An interval `(a, b)` is the translate by its midpoint `(a + b) / 2` of the symmetric interval of the
same length. The translation carries Lebesgue measure on the one to Lebesgue measure on the other,
so that quantities that are invariant under translations can be computed on symmetric intervals,
where the reflection `x ↦ -x` acts.

## Main results

* `TauCeti.measurePreserving_add_midpoint_restrict_Ioo`: the translation by the midpoint.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The translation by the midpoint** `(a + b) / 2` carries Lebesgue measure on the symmetric
interval of length `b - a` to Lebesgue measure on `(a, b)`. -/
theorem measurePreserving_add_midpoint_restrict_Ioo (a b : ℝ) :
    MeasurePreserving (· + (a + b) / 2)
      (volume.restrict (Ioo (-((b - a) / 2)) ((b - a) / 2))) (volume.restrict (Ioo a b)) := by
  have h := (measurePreserving_add_right volume ((a + b) / 2)).restrict_preimage_emb
    (measurableEmbedding_addRight _) (Ioo a b)
  rwa [preimage_add_const_Ioo, (by ring : a - (a + b) / 2 = -((b - a) / 2)),
    (by ring : b - (a + b) / 2 = (b - a) / 2)] at h

end TauCeti
