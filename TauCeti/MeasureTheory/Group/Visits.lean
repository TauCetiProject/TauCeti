/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The measure of visits to a set

For a measure-preserving action, integrate the volume of visits over the initial point.
The result is the product of the parameter volume and the measure of the target.
-/

public section

open MeasureTheory Set

section Visits

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X]
  [MeasurableSMul₂ H X] {m : Measure H} [SFinite m] {B : Set H} {A : Set X}

/-- The volume of parameters in `B` that send a point into `A` depends measurably on the point. -/
theorem MeasurableSet.measurable_visits (hb : MeasurableSet B) (ha : MeasurableSet A) :
    Measurable (fun x : X ↦ m (B ∩ (· • x) ⁻¹' A)) :=
  measurable_measure_prodMk_right ((hb.preimage measurable_fst).inter
    (ha.preimage (measurable_fst.smul measurable_snd)))

/-- The integral of the volume of visits to `A` is the product of the two measures.
The scalar multiplication need only be measurable and preserve the measure. -/
theorem MeasurableSet.lintegral_visits {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure H X μ] (hb : MeasurableSet B) (ha : MeasurableSet A) :
    ∫⁻ x, m (B ∩ (· • x) ⁻¹' A) ∂μ = m B * μ A := by
  have hs := (MeasurePreserving.id m).skew_product (g := fun u x ↦ u • x)
    measurable_smul (.of_forall fun u ↦ (measurePreserving_smul u μ).map_eq)
  rw [← Measure.prod_prod, ← hs.measure_preimage (hb.prod ha).nullMeasurableSet,
    Measure.prod_apply_symm (hs.measurable (hb.prod ha))]
  apply lintegral_congr
  intro x
  apply congrArg (fun S ↦ m S)
  ext u
  simp

end Visits
