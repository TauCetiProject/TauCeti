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
`EuclideanSpace.listCoordinates` is the linear equivalence from `EuclideanSpace 𝕜 A` to
`Fin l.length → 𝕜` that reads the coordinates in the order of the list.

## Main definitions

* `EuclideanSpace.listCoordinates`: the coordinates of `𝕜^A`, read along a list.

## Main results

* `EuclideanSpace.listCoordinates_apply`, `EuclideanSpace.listCoordinates_symm_apply`: the
  coordinates of the equivalence and of its inverse.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 ι : Type*} [Ring 𝕜] {A : Set ι} {l : List ι}

/-- The coordinates of `𝕜^A`, read along a list `l` enumerating `A` once each. -/
def listCoordinates (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup) :
    EuclideanSpace 𝕜 A ≃ₗ[𝕜] (Fin l.length → 𝕜) :=
  letI := Classical.decEq ι
  (WithLp.linearEquiv 2 𝕜 (A → 𝕜)).trans (LinearEquiv.funCongrLeft 𝕜 𝕜
    ((List.Nodup.getEquiv l hnd).trans (Equiv.subtypeEquivRight hl)))

/-- The `k`-th coordinate of `listCoordinates hl hnd ζ` is the coordinate of `ζ` at the `k`-th
entry of the list `l`. -/
@[simp]
theorem listCoordinates_apply (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup) (ζ : EuclideanSpace 𝕜 A)
    (k : Fin l.length) :
    listCoordinates hl hnd ζ k = ζ ⟨l.get k, (hl _).1 (List.get_mem l k)⟩ :=
  (rfl)

/-- The coordinate of `(listCoordinates hl hnd).symm f` at the `k`-th entry of the list `l` is the
`k`-th coordinate of `f`. -/
@[simp]
theorem listCoordinates_symm_apply (hl : ∀ j, j ∈ l ↔ j ∈ A) (hnd : l.Nodup)
    (f : Fin l.length → 𝕜) (k : Fin l.length) :
    (listCoordinates hl hnd).symm f ⟨l[(k : ℕ)], (hl _).1 (List.getElem_mem k.isLt)⟩ = f k :=
  (listCoordinates_apply hl hnd _ k).symm.trans
    (congrFun ((listCoordinates hl hnd).apply_symm_apply f) k)

end EuclideanSpace
