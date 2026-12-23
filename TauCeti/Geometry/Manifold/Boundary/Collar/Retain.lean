/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Components
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Restricting a collar to a part of the boundary

Let `M` be a manifold with boundary and let `A` be an open subset of `∂M`, for instance a union of
boundary components. A smooth collar of `M` restricts to a smooth collar of the open submanifold
`TauCeti.retainBoundary A`, obtained from `M` by deleting the boundary points outside `A`.

## Main definitions

* `TauCeti.SmoothCollar.retain`: the restriction of a smooth collar of `M` to `retainBoundary A`.
-/

public section

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : ℕ∞ω} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {A : Opens ((𝓡∂ (n + 1)).boundary M)}

namespace SmoothCollar

variable (c : SmoothCollar n k M)

private theorem apply_mem_retainBoundary {x : (𝓡∂ (n + 1)).boundary M} (hx : x ∈ A)
    (t : normalIioOpens 1) : c (x, t) ∈ retainBoundary A := by
  by_cases ht : t = normalIioOpensZero one_pos
  · rw [ht, c.apply_zero]
    exact coe_mem_retainBoundary_iff.2 hx
  · refine mem_retainBoundary_iff.2 fun h ↦ (ht ?_).elim
    exact (c.apply_mem_boundary_iff _).1 h

variable (A) in
/-- **The restriction of a collar to a part of the boundary.** A smooth collar of `M` restricts to a
smooth collar of the manifold `retainBoundary A` obtained by deleting the boundary points outside
`A`. -/
def retain : SmoothCollar n k (retainBoundary A) where
  toFun p := ⟨c (retainBoundaryDiffeomorph k A p.1, p.2),
    c.apply_mem_retainBoundary (retainBoundaryDiffeomorph k A p.1).property p.2⟩
  isLocalDiffeomorph' p := by
    have h₁ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) k
        fun x ↦ (retainBoundaryDiffeomorph k A x : (𝓡∂ (n + 1)).boundary M) := fun x ↦
      ((retainBoundaryDiffeomorph k A).isLocalDiffeomorph x).comp
        (hg := isLocalDiffeomorph_subtype_val _)
    have h : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k
        fun p : (𝓡∂ (n + 1)).boundary (retainBoundary A) × normalIioOpens 1 ↦
          c (retainBoundaryDiffeomorph k A p.1, p.2) := fun p ↦
      ((h₁ p.1).prodMap ((Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k).isLocalDiffeomorph
        p.2)).comp (hg := c.isLocalDiffeomorph _)
    exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) (h p)
      (isLocalDiffeomorph_subtype_val _)
      (h.contMDiff.continuous.subtype_mk _).continuousAt
  injective' p q h := by
    have h' := c.injective (congrArg Subtype.val h)
    rw [Prod.mk.injEq, Subtype.val_inj] at h'
    exact Prod.ext ((retainBoundaryDiffeomorph k A).injective h'.1) h'.2
  apply_zero' x := Subtype.ext <|
    (c.apply_zero _).trans (coe_retainBoundaryDiffeomorph_apply x)

/-- The restricted collar has the values of the original collar. -/
@[simp]
theorem coe_retain_apply (p : (𝓡∂ (n + 1)).boundary (retainBoundary A) × normalIioOpens 1) :
    (c.retain A p : M) = c (retainBoundaryDiffeomorph k A p.1, p.2) :=
  (rfl)

end SmoothCollar

end TauCeti
