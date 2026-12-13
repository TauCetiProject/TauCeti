/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.PartitionEntropy

/-!
# Partition entropy of a product coordinate

A coordinate under a product probability has the same entropy as its marginal law.
-/

public section

namespace TauCeti

open MeasureTheory

/-- The entropy of evaluating a coordinate under the product probability is the entropy of the
coordinate's own law. -/
theorem countablePartitionEntropy_eval_infinitePi {ι : Type*} {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (i : ι) [MeasurableSingletonClass (A i)] :
    countablePartitionEntropy (Measure.infinitePi p) (fun x ↦ x i) =
      countablePartitionEntropy (p i) id := by
  have h : MeasurePreserving (fun x : (∀ j, A j) ↦ x i) (Measure.infinitePi p) (p i) :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval p i⟩
  simpa only [Function.id_comp] using countablePartitionEntropy_comp_of_measurePreserving h
    (a := id) measurable_id

end TauCeti
