/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration

/-!
# σ-finiteness of constant filtrations

The constant filtration `MeasureTheory.Filtration.const ι m' hm'` is σ-finite as soon as the
measure is σ-finite on `m'`. In particular the constant filtration at the ambient σ-algebra is
σ-finite for every σ-finite measure, so results on σ-finite filtrations apply to it directly.

## Main declarations

* `MeasureTheory.Filtration.sigmaFiniteFiltration_const`: the instance for a sub-σ-algebra.
* `MeasureTheory.Filtration.sigmaFiniteFiltration_const_self`: the instance for the ambient
  σ-algebra.
-/

public section

namespace MeasureTheory.Filtration

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι] {μ : Measure Ω}

/-- The constant filtration at a sub-σ-algebra on which the measure is σ-finite is σ-finite. -/
instance sigmaFiniteFiltration_const {m' : MeasurableSpace Ω} (hm' : m' ≤ m)
    [SigmaFinite (μ.trim hm')] : SigmaFiniteFiltration μ (const ι m' hm') where
  SigmaFinite i := sigmaFiniteTrim_mono _ (const_apply i).ge

/-- The constant filtration at the ambient σ-algebra is σ-finite for a σ-finite measure. -/
instance sigmaFiniteFiltration_const_self [SigmaFinite μ] :
    SigmaFiniteFiltration μ (const ι m le_rfl) := by
  have : SigmaFinite (μ.trim (le_refl m)) := by rwa [trim_eq_self]
  exact sigmaFiniteFiltration_const le_rfl

end MeasureTheory.Filtration
