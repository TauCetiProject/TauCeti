/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of bounded families

An element of `lp` at exponent infinity has a uniform pointwise norm bound. An almost everywhere
strongly measurable family in this space is therefore integrable against any finite measure on
its index type.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace lp

/-- A bounded family of vectors is integrable against a finite measure on its index type
whenever it is almost everywhere strongly measurable. -/
theorem integrable_of_aestronglyMeasurable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (f : lp (fun _ : α ↦ E) ∞) (hf : AEStronglyMeasurable f μ) : Integrable f μ :=
  (memLp_top_of_bound hf ‖f‖
    (Filter.Eventually.of_forall (lp.norm_apply_le_norm ENNReal.top_ne_zero f))).integrable le_top

end lp
