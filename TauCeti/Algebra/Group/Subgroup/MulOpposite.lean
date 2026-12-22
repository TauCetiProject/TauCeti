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
indices and relative indices, and turns conjugation by `g` into conjugation by `op g⁻¹`.

## Main results

* `Subgroup.relIndex_op`, `Subgroup.index_op`: `H.op` has the same (relative) index as `H`.
* `Subgroup.op_conjAct_smul`: the opposite of the conjugate `g H g⁻¹` is the conjugate of `H.op`
  by `op g⁻¹`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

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

/-- In the opposite group, the conjugate `g H g⁻¹` is the conjugate of `H.op` by `op g⁻¹`. -/
theorem op_conjAct_smul (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).op = ConjAct.toConjAct (MulOpposite.op g⁻¹) • H.op := by
  ext x
  simp only [mem_op, mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul]
  simp [mul_assoc]

end Subgroup
