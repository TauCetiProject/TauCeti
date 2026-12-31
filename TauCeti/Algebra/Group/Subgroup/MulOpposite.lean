/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index

/-!
# Subgroups of the opposite group

Passing from a subgroup `H` of `G` to the subgroup `H.op` of the opposite group `Gᵐᵒᵖ` preserves
finiteness, indices and relative indices, and turns conjugation by `g` into conjugation by `op g⁻¹`.

## Main results

* `Subgroup.instFiniteOp`: `H.op` is finite when `H` is.
* `Subgroup.relIndex_op`, `Subgroup.index_op`: `H.op` has the same (relative) index as `H`.
* `Subgroup.isFiniteRelIndex_op_iff`, `Subgroup.finiteIndex_op_iff`: `H.op` has finite (relative)
  index exactly when `H` does. The implications from `H` to `H.op` are instances.
* `Subgroup.op_conjAct_smul`: the opposite of the conjugate `g H g⁻¹` is the conjugate of `H.op`
  by `op g⁻¹`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

@[to_additive]
instance instFiniteOp (H : Subgroup G) [Finite H] : Finite H.op :=
  .of_equiv _ H.equivOp

/-- Passing to the opposite group preserves relative indices. -/
@[to_additive (attr := simp) /-- Passing to the opposite group preserves relative indices. -/]
theorem relIndex_op (H K : Subgroup G) : H.op.relIndex K.op = H.relIndex K := by
  have hH : H.op.comap (MulEquiv.inv' G).toMonoidHom = H := by ext; simp
  have hK : K.map (MulEquiv.inv' G).toMonoidHom = K.op := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x.unop⁻¹, inv_mem hx, by simp⟩⟩
    rintro ⟨k, hk, rfl⟩
    simpa using hk
  rw [← hK, ← relIndex_comap, hH]

/-- Passing to the opposite group preserves indices. -/
@[to_additive (attr := simp) /-- Passing to the opposite group preserves indices. -/]
theorem index_op (H : Subgroup G) : H.op.index = H.index := by
  rw [← relIndex_top_right, ← op_top, relIndex_op, relIndex_top_right]

/-- `H.op` has finite relative index in `K.op` exactly when `H` has finite relative index in `K`. -/
@[to_additive (attr := simp) /-- `H.op` has finite relative index in `K.op` exactly when `H` has
finite relative index in `K`. -/]
theorem isFiniteRelIndex_op_iff {H K : Subgroup G} :
    H.op.IsFiniteRelIndex K.op ↔ H.IsFiniteRelIndex K := by
  simp only [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_op]

/-- `H.op` has finite index exactly when `H` has finite index. -/
@[to_additive (attr := simp) /-- `H.op` has finite index exactly when `H` has finite index. -/]
theorem finiteIndex_op_iff {H : Subgroup G} : H.op.FiniteIndex ↔ H.FiniteIndex := by
  simp only [finiteIndex_iff, index_op]

@[to_additive]
instance instIsFiniteRelIndexOp (H K : Subgroup G) [H.IsFiniteRelIndex K] :
    H.op.IsFiniteRelIndex K.op :=
  isFiniteRelIndex_op_iff.2 inferInstance

@[to_additive]
instance instFiniteIndexOp (H : Subgroup G) [H.FiniteIndex] : H.op.FiniteIndex :=
  finiteIndex_op_iff.2 inferInstance

/-- In the opposite group, the conjugate `g H g⁻¹` is the conjugate of `H.op` by `op g⁻¹`. -/
theorem op_conjAct_smul (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).op = ConjAct.toConjAct (MulOpposite.op g⁻¹) • H.op := by
  ext x
  simp only [mem_op, mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul]
  simp [mul_assoc]

end Subgroup
