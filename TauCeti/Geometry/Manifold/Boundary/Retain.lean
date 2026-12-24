/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Geometry.Manifold.Boundary.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Sets.Clopens

/-!
# Retaining a part of the boundary

Let `M` be a manifold with boundary and let `A` be an open subset of `∂M`, for instance a union of
boundary components. Deleting from `M` the boundary points outside `A` leaves an open
subset `M_A` of `M`, a manifold whose boundary is `A`. This file identifies `∂M_A` with `A` as a
smooth manifold. A smooth collar of `M` restricts to one of `M_A`; see
`TauCeti.Geometry.Manifold.Boundary.Collar.Retain`.

This reduces constructions along a part of the boundary, such as gluing along some of its
components, to constructions along the whole boundary of an open submanifold.

## Main definitions

* `TauCeti.retainBoundary`: the open subset of `M` obtained by deleting the boundary points
  outside `A`.
* `TauCeti.retainBoundaryDiffeomorph`: the diffeomorphism from the boundary of `retainBoundary A`
  to `A`.

## Main results

* `TauCeti.interior_subset_retainBoundary`: no interior point is deleted.
* `TauCeti.coe_mem_retainBoundary_iff`: the boundary points of `M` that are retained are the points
  of `A`.
* `TauCeti.mem_retainBoundary_or_mem_retainBoundary_compl`,
  `TauCeti.mem_interior_of_mem_retainBoundary_of_mem_retainBoundary_compl`: for a clopen part `C` of
  the boundary, every point is retained with `C` or with its complement, and the points retained
  with both are interior points.
-/

public section

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {k : ℕ∞ω} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (A : Opens ((𝓡∂ (n + 1)).boundary M))

/-- **Retaining a part of the boundary.** For an open subset `A` of the boundary of `M`, the open
subset of `M` obtained by deleting the boundary points outside `A`. It is a manifold with boundary
`A`. -/
def retainBoundary : Opens M where
  carrier := {x | ∀ h : x ∈ (𝓡∂ (n + 1)).boundary M, ⟨x, h⟩ ∈ A}
  is_open' := by
    have h : {x | ∀ h : x ∈ (𝓡∂ (n + 1)).boundary M, ⟨x, h⟩ ∈ A} =
        (Subtype.val '' (A : Set ((𝓡∂ (n + 1)).boundary M))ᶜ)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, not_exists, not_not, SetLike.mem_coe]
    rw [h, isOpen_compl_iff]
    exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isClosedEmbedding_subtypeVal
      |>.isClosedMap _ A.isOpen.isClosed_compl

variable {A}

/-- A point is retained when it is an interior point or a point of `A`. -/
theorem mem_retainBoundary_iff {x : M} :
    x ∈ retainBoundary A ↔ ∀ h : x ∈ (𝓡∂ (n + 1)).boundary M, ⟨x, h⟩ ∈ A :=
  Iff.rfl

/-- The points of `A` are retained. -/
@[simp]
theorem coe_mem_retainBoundary_iff {x : (𝓡∂ (n + 1)).boundary M} :
    (x : M) ∈ retainBoundary A ↔ x ∈ A :=
  ⟨fun h ↦ h x.property, fun h _ ↦ h⟩

/-- Interior points are retained. -/
theorem mem_retainBoundary_of_mem_interior {x : M} (hx : x ∈ (𝓡∂ (n + 1)).interior M) :
    x ∈ retainBoundary A := fun h ↦ by
  rw [← (𝓡∂ (n + 1)).compl_interior] at h
  exact (h hx).elim

variable (A) in
/-- The interior of `M` is contained in `retainBoundary A`. -/
theorem interior_subset_retainBoundary : (𝓡∂ (n + 1)).interior M ⊆ retainBoundary A :=
  fun _ ↦ mem_retainBoundary_of_mem_interior

variable (M) in
/-- Retaining the whole boundary gives all of `M`. -/
@[simp]
theorem retainBoundary_top : retainBoundary (⊤ : Opens ((𝓡∂ (n + 1)).boundary M)) = ⊤ :=
  Opens.ext <| eq_univ_of_forall fun _ _ ↦ mem_univ _

section Clopens

variable (C : Clopens ((𝓡∂ (n + 1)).boundary M))

/-- Every point is retained with a clopen part `C` of the boundary or with its complement. -/
theorem mem_retainBoundary_or_mem_retainBoundary_compl (x : M) :
    x ∈ retainBoundary C.toOpens ∨ x ∈ retainBoundary Cᶜ.toOpens := by
  by_contra! h
  simp only [mem_retainBoundary_iff, not_forall] at h
  obtain ⟨⟨_, hC⟩, ⟨_, hC'⟩⟩ := h
  exact hC' (Clopens.mem_compl_toOpens_iff.2 (mt Clopens.mem_toOpens_iff.2 hC))

variable {C}

/-- A point retained both with `C` and with its complement is an interior point. -/
theorem mem_interior_of_mem_retainBoundary_of_mem_retainBoundary_compl {x : M}
    (hx : x ∈ retainBoundary C.toOpens) (hx' : x ∈ retainBoundary Cᶜ.toOpens) :
    x ∈ (𝓡∂ (n + 1)).interior M := by
  rw [← (𝓡∂ (n + 1)).compl_boundary]
  exact fun h ↦ Clopens.mem_compl_toOpens_iff.1 (mem_retainBoundary_iff.1 hx' h)
    (Clopens.mem_toOpens_iff.1 (mem_retainBoundary_iff.1 hx h))

/-- The points of `C` are not retained with the complement of `C`. -/
theorem coe_notMem_retainBoundary_compl {x : (𝓡∂ (n + 1)).boundary M} (hx : x ∈ C) :
    (x : M) ∉ retainBoundary Cᶜ.toOpens :=
  fun h ↦ Clopens.mem_compl_toOpens_iff.1 (coe_mem_retainBoundary_iff.1 h) hx

end Clopens

variable (A) in
/-- The inclusion of the boundary of `retainBoundary A` into `A`. -/
private def retainBoundaryInclusion (x : (𝓡∂ (n + 1)).boundary (retainBoundary A)) : A :=
  ⟨⟨x, (𝓡∂ (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.1 x.property⟩, x.val.property _⟩

private theorem isLocalDiffeomorph_retainBoundaryInclusion :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (retainBoundaryInclusion A) := by
  have h := isLocalDiffeomorph_subtype_val (I := 𝓡∂ (n + 1)) (n := k) (U := retainBoundary A)
  intro x
  -- Followed by the inclusion of `A` into `∂M`, the map is the restriction to the boundaries of the
  -- inclusion of an open subset of `M`.
  have hx : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) k (Subtype.val ∘ retainBoundaryInclusion A) x :=
    (h.isLocalDiffeomorph_restrictBoundary x).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y ↦ Subtype.ext (h.coe_restrictBoundary_apply y).symm
  exact hx.of_comp_left (isLocalDiffeomorph_subtype_val _) <| Continuous.continuousAt <|
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

private theorem bijective_retainBoundaryInclusion :
    Function.Bijective (retainBoundaryInclusion A) := by
  refine ⟨fun x y h ↦ Subtype.ext <| Subtype.ext ?_, fun a ↦ ?_⟩
  · exact congrArg (fun a : A ↦ ((a : (𝓡∂ (n + 1)).boundary M) : M)) h
  · exact ⟨⟨⟨a, coe_mem_retainBoundary_iff.2 a.property⟩,
      (𝓡∂ (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.2 a.val.property⟩, rfl⟩

variable (A k) in
/-- **The boundary of `retainBoundary A` is `A`**, as a smooth manifold. -/
def retainBoundaryDiffeomorph :
    (𝓡∂ (n + 1)).boundary (retainBoundary A) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ A :=
  isLocalDiffeomorph_retainBoundaryInclusion.diffeomorphOfBijective
    bijective_retainBoundaryInclusion

/-- The diffeomorphism from the boundary of `retainBoundary A` to `A` does not move points. -/
@[simp]
theorem coe_retainBoundaryDiffeomorph_apply (x : (𝓡∂ (n + 1)).boundary (retainBoundary A)) :
    ((retainBoundaryDiffeomorph k A x : (𝓡∂ (n + 1)).boundary M) : M) = (x : retainBoundary A) := by
  rw [retainBoundaryDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  rfl

/-- The inverse diffeomorphism from `A` to the boundary of `retainBoundary A` does not move
points. -/
@[simp]
theorem coe_retainBoundaryDiffeomorph_symm_apply (a : A) :
    (((retainBoundaryDiffeomorph k A).symm a : retainBoundary A) : M) =
      (a : (𝓡∂ (n + 1)).boundary M) := by
  rw [← coe_retainBoundaryDiffeomorph_apply (k := k), Diffeomorph.apply_symm_apply]

end TauCeti
