/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strong measurability of a vector with an added coordinate

A vector of strongly measurable functions with one more strongly measurable function added as
the last coordinate (`Fin.snoc`) is strongly measurable.
-/

public section

namespace MeasureTheory

/-- A vector with an added last coordinate is strongly measurable if both parts are. -/
theorem StronglyMeasurable.finSnoc {Ω β : Type*} [TopologicalSpace β] {m : MeasurableSpace Ω}
    {d : ℕ} {x : Ω → Fin d → β} {y : Ω → β} (hx : StronglyMeasurable[m] x)
    (hy : StronglyMeasurable[m] y) :
    StronglyMeasurable[m] fun ω ↦ (Fin.snoc (x ω) (y ω) : Fin (d + 1) → β) := by
  have hc : Continuous fun p : (Fin d → β) × β ↦ (Fin.snoc p.1 p.2 : Fin (d + 1) → β) :=
    Continuous.finSnoc (A := fun _ ↦ β) continuous_fst continuous_snd
  exact hc.comp_stronglyMeasurable (hx.prodMk hy)

end MeasureTheory
