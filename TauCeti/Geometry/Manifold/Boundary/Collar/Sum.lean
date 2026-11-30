/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Sum

/-!
# Collars of a disjoint union

Let `M` and `M'` be `C^k` manifolds with boundary modelled on the half-space `𝓡∂ (n + 1)`, and
identify `∂(M ⊕ M')` with `∂M ⊕ ∂M'` (`TauCeti.boundarySumDiffeomorph`). Smooth collars `c` of `M`
and `c'` of `M'` give the smooth collar `c ⊕ c'` of `M ⊕ M'` (`TauCeti.SmoothCollar.sum`), which
is `c` on `∂M × [0, 1)` and `c'` on `∂M' × [0, 1)`.

This file only constructs collars of a disjoint union from collars of its summands; it does not
show that every collar of `M ⊕ M'` arises this way.
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']

/-! ### Collars of a disjoint union -/

namespace SmoothCollar

/-- **The collar of a disjoint union.** Smooth collars `c` of `M` and `c'` of `M'` give the smooth
collar of `M ⊕ M'` that is `c` on `∂M × [0, 1)` and `c'` on `∂M' × [0, 1)`. -/
def sum (c : SmoothCollar n k M) (c' : SmoothCollar n k M') :
    SmoothCollar n k (M ⊕ M') where
  toFun p := Sum.elim (fun x ↦ Sum.inl (c (x, p.2))) (fun x ↦ Sum.inr (c' (x, p.2)))
    (boundarySumSplit p.1)
  isLocalDiffeomorph' := by
    rintro ⟨q, t⟩
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q
    · refine IsLocalDiffeomorphAt.of_comp_right (e := Prod.map (boundarySumInl M') id) ?_
        ((isLocalDiffeomorph_boundarySumInl k M' x).prodMap
          ((Diffeomorph.refl _ _ _).isLocalDiffeomorph t))
      convert (c.isLocalDiffeomorph (x, t)).comp
        (hg := isLocalDiffeomorph_sumInl (M' := M') _) using 1
      ext; simp
    · refine IsLocalDiffeomorphAt.of_comp_right (e := Prod.map (boundarySumInr M) id) ?_
        ((isLocalDiffeomorph_boundarySumInr k M x).prodMap
          ((Diffeomorph.refl _ _ _).isLocalDiffeomorph t))
      convert (c'.isLocalDiffeomorph (x, t)).comp
        (hg := isLocalDiffeomorph_sumInr (M := M) _) using 1
      ext; simp
  injective' := by
    rintro ⟨q, t⟩ ⟨q', t'⟩ h
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q <;>
    obtain ⟨x', rfl⟩ | ⟨x', rfl⟩ := boundarySumInl_or_boundarySumInr q' <;>
    simp only [boundarySumSplit_boundarySumInl, boundarySumSplit_boundarySumInr, Sum.elim_inl,
      Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c.injective h)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c'.injective h)
      rfl
  apply_zero' q := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := boundarySumInl_or_boundarySumInr q
    · simp
    · simp

variable (c : SmoothCollar n k M) (c' : SmoothCollar n k M')

@[simp]
theorem sum_apply_boundarySumInl (x : (𝓡∂ (n + 1)).boundary M) (t : normalIioOpens 1) :
    c.sum c' (boundarySumInl M' x, t) = Sum.inl (c (x, t)) :=
  congrArg (Sum.elim _ _) (boundarySumSplit_boundarySumInl x)

@[simp]
theorem sum_apply_boundarySumInr (x : (𝓡∂ (n + 1)).boundary M') (t : normalIioOpens 1) :
    c.sum c' (boundarySumInr M x, t) = Sum.inr (c' (x, t)) :=
  congrArg (Sum.elim _ _) (boundarySumSplit_boundarySumInr x)

end SmoothCollar

end TauCeti
