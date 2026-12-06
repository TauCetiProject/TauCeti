/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Topology.UnitInterval

/-!
# Labelled two-class models

`classModel` uses `MeasureTheory.Measure.map` to attach a Boolean label to each class measure,
then adds the labelled measures with weights `p` and `1 - p`. `classModel_fst_map` computes the
feature marginal, and `classModel_prod_true` computes the mass of the part of a feature set
labelled `true`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability.DiscriminantAnalysis

variable {X : Type*} [MeasurableSpace X]

/-- The labelled measure for prior `p` and class measures `Q`: the `true` class is weighted by `p`
and the `false` class by `1 - p`. The class measures need not be normalized. -/
noncomputable def classModel (p : unitInterval) (Q : Bool → Measure X) : Measure (X × Bool) :=
  unitInterval.toNNReal p • (Q true).map (fun x ↦ (x, true)) +
    unitInterval.toNNReal (unitInterval.symm p) • (Q false).map (fun x ↦ (x, false))

/-- The feature marginal of `classModel p Q` is the mixture of `Q true` and `Q false`
with weights `p` and `1 - p`. -/
@[simp]
theorem classModel_fst_map (p : unitInterval) (Q : Bool → Measure X) :
    (classModel p Q).map Prod.fst =
      unitInterval.toNNReal p • Q true + unitInterval.toNNReal (unitInterval.symm p) • Q false := by
  have hfst : Measurable (Prod.fst : X × Bool → X) := measurable_fst
  have hlabel (b : Bool) : Measurable (fun x : X ↦ (x, b)) :=
    (measurableEmbedding_prod_mk_right b).measurable
  rw [classModel]
  simp only [Measure.map_add _ _ hfst, Measure.map_smul _ hfst.aemeasurable,
    Measure.map_map hfst (hlabel _), Function.comp_def, Measure.map_id']

/-- In `classModel p Q`, the mass of the features in `A` labelled `true` is `p` times
the mass of `A` under `Q true`, even when `A` is not measurable. -/
@[simp]
theorem classModel_prod_true (p : unitInterval) (Q : Bool → Measure X) (A : Set X) :
    classModel p Q (A ×ˢ ({true} : Set Bool)) = (unitInterval.toNNReal p : ℝ≥0∞) * Q true A := by
  have htrue : true ∈ ({true} : Set Bool) := Set.mem_singleton _
  have hfalse : false ∉ ({true} : Set Bool) := by simp
  rw [classModel]
  simp only [add_apply, Measure.coe_nnreal_smul_apply,
    (measurableEmbedding_prod_mk_right true).map_apply,
    (measurableEmbedding_prod_mk_right false).map_apply, Set.mk_preimage_prod_left htrue,
    Set.mk_preimage_prod_left_eq_empty hfalse, measure_empty, mul_zero, add_zero]

end TauCeti.Probability.DiscriminantAnalysis
