/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import TauCeti.Order.Partition.Finpartition

/-!
# Finite partitions of a disjoint union

A part `B` of a partition of `α ⊕ β` consists of a finset `B.toLeft` of `α` and a finset `B.toRight`
of `β`. As `B` runs over the parts, the sets `B.toLeft` cover `α` without overlap, and the sets
`B.toRight` cover `β`; either may be empty. This file records the two resulting decompositions, as
equivalences from the disjoint union of these sets.

They are used to cut a matrix with rows `α` and columns `β` into blocks along a partition of its
rows and columns together.

## Main definitions

* `Finpartition.sigmaToLeftEquiv P`: the disjoint union of the sets `B.toLeft` is `α`.
* `Finpartition.sigmaToRightEquiv P`: the disjoint union of the sets `B.toRight` is `β`.
-/

public section

open Finset

namespace Finpartition

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- For a partition `P` of `α ⊕ β`, the elements of `α` in the parts of `P`, taken part by part, are
all the elements of `α`, each occurring once. -/
def sigmaToLeftEquiv (P : Finpartition (univ : Finset (α ⊕ β))) :
    (Σ B : P.parts, B.val.toLeft) ≃ α :=
  (Equiv.sigmaCongrRight fun B => Equiv.subtypeEquivRight fun a => by
    rw [mem_toLeft, ← P.partOf_eq_iff (mem_univ (Sum.inl a))]).trans
      (Equiv.sigmaFiberEquiv fun a => P.partOf (mem_univ (Sum.inl a)))

/-- The equivalence `Finpartition.sigmaToLeftEquiv` forgets the part. -/
@[simp]
theorem sigmaToLeftEquiv_apply (P : Finpartition (univ : Finset (α ⊕ β)))
    (x : Σ B : P.parts, B.val.toLeft) : P.sigmaToLeftEquiv x = x.2 :=
  (rfl)

/-- The inverse of `Finpartition.sigmaToLeftEquiv` finds the part of an element of `α`. -/
@[simp]
theorem sigmaToLeftEquiv_symm_apply (P : Finpartition (univ : Finset (α ⊕ β))) {B : P.parts}
    (x : B.val.toLeft) : P.sigmaToLeftEquiv.symm (x : α) = ⟨B, x⟩ := by
  rw [Equiv.symm_apply_eq, sigmaToLeftEquiv_apply]

/-- For a partition `P` of `α ⊕ β`, the elements of `β` in the parts of `P`, taken part by part, are
all the elements of `β`, each occurring once. -/
def sigmaToRightEquiv (P : Finpartition (univ : Finset (α ⊕ β))) :
    (Σ B : P.parts, B.val.toRight) ≃ β :=
  (Equiv.sigmaCongrRight fun B => Equiv.subtypeEquivRight fun b => by
    rw [mem_toRight, ← P.partOf_eq_iff (mem_univ (Sum.inr b))]).trans
      (Equiv.sigmaFiberEquiv fun b => P.partOf (mem_univ (Sum.inr b)))

/-- The equivalence `Finpartition.sigmaToRightEquiv` forgets the part. -/
@[simp]
theorem sigmaToRightEquiv_apply (P : Finpartition (univ : Finset (α ⊕ β)))
    (x : Σ B : P.parts, B.val.toRight) : P.sigmaToRightEquiv x = x.2 :=
  (rfl)

/-- The inverse of `Finpartition.sigmaToRightEquiv` finds the part of an element of `β`. -/
@[simp]
theorem sigmaToRightEquiv_symm_apply (P : Finpartition (univ : Finset (α ⊕ β))) {B : P.parts}
    (x : B.val.toRight) : P.sigmaToRightEquiv.symm (x : β) = ⟨B, x⟩ := by
  rw [Equiv.symm_apply_eq, sigmaToRightEquiv_apply]

end Finpartition
