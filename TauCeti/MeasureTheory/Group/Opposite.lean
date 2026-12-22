/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Invariant measures on the opposite magma

Right multiplication on the original magma becomes left multiplication on its opposite.

* `MeasureTheory.measurableEmbedding_op` (`MeasureTheory.measurableEmbedding_addOp`):
  `MulOpposite.op` (`AddOpposite.op`) is a measurable embedding.
* `MeasureTheory.instMeasurableInvMulOpposite` (`MeasureTheory.instMeasurableNegAddOpposite`):
  measurable inversion (negation) transfers to the opposite type.
* `MeasureTheory.Measure.isMulLeftInvariant_map_op`: sending a right-invariant measure to the
  opposite magma makes it left-invariant.
-/

public section

namespace MeasureTheory

open MulOpposite in
/-- The canonical map `MulOpposite.op : G → Gᵐᵒᵖ` is a measurable embedding. -/
@[to_additive measurableEmbedding_addOp /-- The canonical map `AddOpposite.op : G → Gᵃᵒᵖ` is a
measurable embedding. -/]
theorem measurableEmbedding_op {G : Type*} [MeasurableSpace G] :
    MeasurableEmbedding (op : G → Gᵐᵒᵖ) :=
  .of_measurable_inverse measurable_mul_op
    (by rw [Set.range_eq_univ.2 op_surjective]; exact MeasurableSet.univ)
    measurable_mul_unop unop_op

open MulOpposite in
/-- Inversion on the opposite type `Gᵐᵒᵖ` is measurable when inversion on `G` is measurable. -/
@[to_additive
/-- Negation on the additive opposite type `Gᵃᵒᵖ` is measurable when negation on `G` is
measurable. -/]
instance instMeasurableInvMulOpposite {G : Type*} [MeasurableSpace G] [Inv G] [MeasurableInv G] :
    MeasurableInv Gᵐᵒᵖ :=
  ⟨measurable_mul_op.comp (measurable_inv.comp measurable_mul_unop)⟩

open MulOpposite in
/-- Sending a right-invariant measure to the opposite magma makes it left-invariant. -/
@[to_additive /-- Sending a right-addition-invariant measure to the additive opposite makes it
left-addition-invariant. -/]
instance Measure.isMulLeftInvariant_map_op
    {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableConstSMul Gᵐᵒᵖ G]
    (ν : Measure G) [ν.IsMulRightInvariant] : (Measure.map op ν).IsMulLeftInvariant := by
  have hr (a : G) : Measurable (· * a) := measurable_const_smul (op a)
  refine ⟨fun g ↦ ?_⟩
  have hl : Measurable (g * ·) := measurable_mul_op.comp ((hr (unop g)).comp measurable_mul_unop)
  have hcomp : (g * ·) ∘ op = op ∘ (· * unop g) := by
    funext s
    rw [Function.comp_apply, Function.comp_apply, MulOpposite.op_mul, op_unop]
  rw [Measure.map_map hl measurable_mul_op, hcomp,
    ← Measure.map_map measurable_mul_op (hr (unop g)),
    map_mul_right_eq_self]

end MeasureTheory
