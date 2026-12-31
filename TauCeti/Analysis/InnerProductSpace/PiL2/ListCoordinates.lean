/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean coordinates read along a list

For a set `A` of coordinates and a duplicate-free list `l` enumerating it,
`EuclideanSpace.listCoordinates` is the linear equivalence from `EuclideanSpace ℂ A` to
`Fin l.length → ℂ` that reads the coordinates in the order of the list.

## Main definitions

* `EuclideanSpace.listCoordinates`: the coordinates of `ℂ^A`, read along a list.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} {A : Set ι} {l : List ι}

/-- The complex coordinates of `ℂ^A`, read along a list `l` enumerating `A` once each. -/
def listCoordinates (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup) :
    EuclideanSpace ℂ A ≃ₗ[ℂ] (Fin l.length → ℂ) :=
  letI := Classical.decEq ι
  (WithLp.linearEquiv 2 ℂ (A → ℂ)).trans (LinearEquiv.funCongrLeft ℂ ℂ
    ((List.Nodup.getEquiv l hnd).trans (Equiv.subtypeEquivRight hl)))

/-- The `k`-th coordinate of `listCoordinates hl hnd ζ` is the coordinate of `ζ` at the `k`-th
entry of the list `l`. -/
theorem listCoordinates_apply (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup) (ζ : EuclideanSpace ℂ A)
    (k : Fin l.length) :
    listCoordinates hl hnd ζ k = ζ ⟨l.get k, (hl _).1 (List.get_mem l k)⟩ :=
  (rfl)

end EuclideanSpace
