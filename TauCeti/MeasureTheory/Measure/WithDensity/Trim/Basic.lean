/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Densities on a sub-σ-algebra

Let `m` be a sub-σ-algebra and let `P` and `Q` be measures. A function `G` is a density of `Q` with
respect to `P` on `m` if `Q s = ∫⁻ ω in s, G ω ∂P` for every `m`-measurable set `s`. This means that
`Q` and `P.withDensity G` have the same restriction to `m`. The function `G` need not be measurable,
and outside `m` the measures need not be related.

## Main results

* `MeasureTheory.trim_eq_trim_withDensity_of_forall_setLIntegral_eq`: `Q` and `P.withDensity G` have
  the same restriction to `m` if `G` is a density of `Q` on `m`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

/-- If `Q` has the density `G` with respect to `P` on the sets of a sub-σ-algebra `m`, then `Q` and
`P.withDensity G` agree on `m`. -/
theorem trim_eq_trim_withDensity_of_forall_setLIntegral_eq (hm : m ≤ mΩ) {G : Ω → ℝ≥0∞}
    (h : ∀ s, MeasurableSet[m] s → Q s = ∫⁻ ω in s, G ω ∂P) :
    Q.trim hm = (P.withDensity G).trim hm := by
  refine @Measure.ext _ m _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, h s hs,
    withDensity_apply _ (hm s hs)]

end MeasureTheory
