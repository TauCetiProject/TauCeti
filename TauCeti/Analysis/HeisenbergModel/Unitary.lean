/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.HeisenbergModel.Basic

/-!
# Representations of a Heisenberg datum on a Hilbert space are unitary

The operators `ϱ x` of a representation of a Heisenberg datum are linear isometries, and
`ϱ x (ϱ (-x) v) = v` makes each of them onto. On a complex Hilbert space they are therefore
unitary.

## Main results

* `TauCeti.HeisenbergDatum.Representation.apply_mem_unitary`: the operators of a representation
  of a Heisenberg datum on a complex Hilbert space are unitary.
* `TauCeti.HeisenbergDatum.Representation.linearIsometryEquiv`: `ϱ x` as a linear isometry
  equivalence.
* `TauCeti.HeisenbergDatum.Representation.inner_apply_apply`,
  `TauCeti.HeisenbergDatum.Representation.adjoint_apply`: they preserve the inner product, and the
  adjoint of `ϱ x` is `ϱ (-x)`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

section Normed

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The operator `ϱ x` of a representation of a Heisenberg datum on a complex normed space, as a
linear isometry equivalence: it is an isometry, onto since `ϱ x (ϱ (-x) v) = v`. -/
noncomputable def linearIsometryEquiv (ϱ : β.Representation Y) (x : W) : Y ≃ₗᵢ[ℂ] Y :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ϱ x : Y →ₗ[ℂ] Y), norm_map' := ϱ.norm_apply x }
    fun v ↦ ⟨ϱ (-x) v, ϱ.apply_neg_apply x v⟩

@[simp]
theorem linearIsometryEquiv_apply (ϱ : β.Representation Y) (x : W) (v : Y) :
    ϱ.linearIsometryEquiv x v = ϱ x v := by
  rw [linearIsometryEquiv]
  exact congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) v

/-- The inverse of `ϱ.linearIsometryEquiv x` is `ϱ.linearIsometryEquiv (-x)`. -/
@[simp]
theorem linearIsometryEquiv_symm (ϱ : β.Representation Y) (x : W) :
    (ϱ.linearIsometryEquiv x).symm = ϱ.linearIsometryEquiv (-x) := by
  ext v
  rw [LinearIsometryEquiv.symm_apply_eq]
  simp

/-- `ϱ.linearIsometryEquiv x`, as a bounded operator, is `ϱ x`. -/
theorem coe_linearIsometryEquiv (ϱ : β.Representation Y) (x : W) :
    ((ϱ.linearIsometryEquiv x : Y ≃L[ℂ] Y) : Y →L[ℂ] Y) = ϱ x :=
  ContinuousLinearMap.ext (ϱ.linearIsometryEquiv_apply x)

end Normed

/-- The operators of a representation of a Heisenberg datum on a complex Hilbert space are
unitary: they are isometries, and `ϱ x` is onto since `ϱ x (ϱ (-x) v) = v`. -/
theorem apply_mem_unitary (ϱ : β.Representation X) (x : W) :
    ϱ x ∈ unitary (X →L[ℂ] X) := by
  rw [← ϱ.coe_linearIsometryEquiv x]
  exact (Unitary.linearIsometryEquiv.symm (ϱ.linearIsometryEquiv x)).property

omit [CompleteSpace X] in
/-- The operators of a representation of a Heisenberg datum on a complex inner product space
preserve the inner product. -/
@[simp]
theorem inner_apply_apply (ϱ : β.Representation X) (x : W) (f g : X) :
    ⟪ϱ x f, ϱ x g⟫_ℂ = ⟪f, g⟫_ℂ := by
  simpa using (ϱ.linearIsometryEquiv x).inner_map_map f g

/-- The adjoint of the operator `ϱ x` of a representation of a Heisenberg datum on a complex
Hilbert space is `ϱ (-x)`. -/
@[simp]
theorem adjoint_apply (ϱ : β.Representation X) (x : W) :
    ContinuousLinearMap.adjoint (ϱ x) = ϱ (-x) := by
  -- The adjoint of a surjective linear isometry is its inverse, here `ϱ (-x)`.
  rw [← ϱ.coe_linearIsometryEquiv x, LinearIsometryEquiv.adjoint_eq_symm, linearIsometryEquiv_symm,
    coe_linearIsometryEquiv]

end TauCeti.HeisenbergDatum.Representation
