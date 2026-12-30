/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrals over a half-plane

Let `α` be a partially ordered space with a second-countable topology in which the order is closed
and whose open sets are measurable. Then the closed half-plane `{(s, t) | s ≤ t}` of `α × α` is
measurable, and slicing it along either coordinate gives half-lines. For an s-finite measure `μ` on
`α`, this file records the resulting identities for lower integrals:

* for every set `S`, `∫_S μ (S ∩ [t, ∞)) dμ(t) = ∫_S μ (S ∩ (-∞, t]) dμ(t)`, both being the
  `μ ⊗ μ`-measure of the pairs `s ≤ t` in `S × S`;
* if the order is linear, `μ(S)² ≤ 2 ∫_S μ (S ∩ (-∞, t]) dμ(t)`, the inequality `∫ F dF ≥ F² / 2`
  for a distribution function `F`.

## Main results

* `MeasureTheory.Measure.setLIntegral_measure_inter_Ici_eq`
* `MeasureTheory.Measure.measure_sq_le_two_mul_setLIntegral_measure_inter_Iic`
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [OpensMeasurableSpace α]

/-- For every set `S`, `∫_S μ (S ∩ [t, ∞)) dμ(t) = ∫_S μ (S ∩ (-∞, t]) dμ(t)`: both are the
`μ ⊗ μ`-measure of `{(s, t) ∈ S × S | s ≤ t}`. -/
theorem setLIntegral_measure_inter_Ici_eq [PartialOrder α] [OrderClosedTopology α]
    (μ : Measure α) [SFinite μ] (S : Set α) :
    ∫⁻ t in S, μ (S ∩ Ici t) ∂μ = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  have hle : MeasurableSet {z : α × α | z.1 ≤ z.2} :=
    measurableSet_le measurable_fst measurable_snd
  have h := (prod_apply (μ := μ.restrict S) (ν := μ.restrict S) hle).symm.trans
    (prod_apply_symm hle)
  simpa only [preimage_ofPred_eq, Ici_def, Iic_def, restrict_apply measurableSet_Ici,
    restrict_apply measurableSet_Iic, inter_comm _ S] using h

/-- **`∫ F dF ≥ F² / 2`.** For every set `S`, `μ(S)² ≤ 2 ∫_S μ (S ∩ (-∞, t]) dμ(t)`: the
square `S × S` is covered by the pairs `s ≤ t` and the pairs `t ≤ s`, and each of these has
`μ ⊗ μ`-measure `∫_S μ (S ∩ (-∞, t]) dμ(t)`. -/
theorem measure_sq_le_two_mul_setLIntegral_measure_inter_Iic [LinearOrder α]
    [OrderClosedTopology α] (μ : Measure α) [SFinite μ] (S : Set α) :
    μ S ^ 2 ≤ 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  set ν := μ.restrict S
  have hA : ν.prod ν {z | z.1 ≤ z.2} = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [prod_apply_symm (measurableSet_le measurable_fst measurable_snd)]
    simp only [preimage_ofPred_eq, Iic_def, ν, restrict_apply measurableSet_Iic, inter_comm _ S]
  have hB : ν.prod ν {z | z.2 ≤ z.1} = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [← hA]
    exact (measurePreserving_swap (μ := ν) (ν := ν)).measure_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding {z | z.1 ≤ z.2}
  calc μ S ^ 2 = ν.prod ν univ := by
        rw [← univ_prod_univ, prod_prod, restrict_apply_univ, sq]
    _ ≤ ν.prod ν ({z | z.1 ≤ z.2} ∪ {z | z.2 ≤ z.1}) :=
        measure_mono fun z _ ↦ le_total z.1 z.2
    _ ≤ ν.prod ν {z | z.1 ≤ z.2} + ν.prod ν {z | z.2 ≤ z.1} := measure_union_le _ _
    _ = 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by rw [hA, hB, two_mul]

end MeasureTheory.Measure
