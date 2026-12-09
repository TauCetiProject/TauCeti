/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Function spaces in the coordinates of a permutation's cycles

A permutation `σ` of `α` splits `α` into the disjoint union of its cycles
(`Equiv.Perm.equivSigmaCycleCarrier`). Correspondingly, functions `α → V` are linearly equivalent
to families, indexed by the cycles `q`, of functions on the points of `q`.

## Main definitions

* `Equiv.Perm.cycleCoordinates`: the linear reindexing of `α → V` by the cycles of `σ`.
-/

public section

namespace Equiv.Perm

variable {α : Type*} (σ : Perm α) {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Reindex a function on a permutation's underlying type by its cycles. -/
noncomputable def cycleCoordinates :
    (α → V) ≃ₗ[k] ((q : σ.SameCycleQuotient) → σ.CycleCarrier q → V) :=
  (LinearEquiv.piCongrLeft' k (fun _ : α ↦ V) σ.equivSigmaCycleCarrier).trans
      (LinearEquiv.piCurry k (fun (q : σ.SameCycleQuotient) (_ : σ.CycleCarrier q) ↦ V))

/-- Evaluating in cycle coordinates is evaluation at the underlying point. -/
@[simp] theorem cycleCoordinates_apply (v : α → V) (q : σ.SameCycleQuotient)
    (x : σ.CycleCarrier q) :
    σ.cycleCoordinates (k := k) v q x = v x.val := by
  simp [cycleCoordinates, Sigma.curry]

/-- Recover a function value by selecting the cycle containing the given point. -/
theorem cycleCoordinates_symm_apply (w : (q : σ.SameCycleQuotient) → σ.CycleCarrier q → V)
    (x : α) (q : σ.SameCycleQuotient) (hq : σ.SameCycle q.out x) :
    (σ.cycleCoordinates (k := k)).symm w x = w q ⟨x, hq⟩ := by
  simpa using congrArg (fun r : (q : σ.SameCycleQuotient) → σ.CycleCarrier q → V ↦ r q ⟨x, hq⟩)
    ((σ.cycleCoordinates (k := k) (V := V)).apply_symm_apply w)

/-- A function value is read off in the coordinates of the cycle `⟦x⟧` of the point `x`. -/
@[simp] theorem cycleCoordinates_symm_apply_mk
    (w : (q : σ.SameCycleQuotient) → σ.CycleCarrier q → V) (x : α) :
    (σ.cycleCoordinates (k := k)).symm w x = w ⟦x⟧ ⟨x, σ.sameCycle_out_iff.mpr rfl⟩ :=
  σ.cycleCoordinates_symm_apply w x _ _

end Equiv.Perm
