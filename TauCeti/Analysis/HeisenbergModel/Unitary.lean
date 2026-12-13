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
-/

public section

namespace TauCeti.HeisenbergDatum.Representation

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The operators of a representation of a Heisenberg datum on a complex Hilbert space are
unitary: they are isometries, and `ϱ x` is onto since `ϱ x (ϱ (-x) v) = v`. -/
theorem apply_mem_unitary (ϱ : β.Representation X) (x : W) :
    ϱ x ∈ unitary (X →L[ℂ] X) := by
  let e : X ≃ₗᵢ[ℂ] X := LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ϱ x : X →ₗ[ℂ] X), norm_map' := ϱ.norm_apply x }
    fun v ↦ ⟨ϱ (-x) v, ϱ.apply_neg_apply x v⟩
  exact (Unitary.linearIsometryEquiv.symm e).property

end TauCeti.HeisenbergDatum.Representation
