/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Sum
public import TauCeti.Geometry.Manifold.Boundary.Sigma
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma

/-!
# Collars of disjoint unions

A family of smooth collars gives a smooth collar of the disjoint union.
Its depth is measured in the collar of the corresponding component.
-/

public noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : ℕ∞ω} {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanHalfSpace (n + 1)) (M i)]
  [∀ i, IsManifold (𝓡∂ (n + 1)) k (M i)] (c : ∀ i, SmoothCollar n k (M i))

local notation "B" => 𝓡∂ (n + 1)
local notation "D" => normalIioOpens 1
local notation "β" => boundarySigmaDiffeomorph (n := n) (k := k) M
local notation "J" => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

private def sigmaFun (p : ↥((B).boundary (Σ i, M i)) × D) : Σ i, M i :=
  let q := (β).symm p.1
  ⟨q.1, c q.1 (q.2, p.2)⟩

private theorem sigmaFun_mk (i : ι) (x : (B).boundary (M i)) (t : D) :
    sigmaFun c (β ⟨i, x⟩, t) = ⟨i, c i (x, t)⟩ := by
  unfold sigmaFun
  have h : (β).symm ((β) ⟨i, x⟩) = ⟨i, x⟩ := (β).symm_apply_apply _
  rw [h]

private theorem isLocalDiffeomorph_sigmaFun : IsLocalDiffeomorph J B k (sigmaFun c) := by
  rintro ⟨q, t⟩
  obtain ⟨⟨i, x⟩, rfl⟩ : ∃ y, (β) y = q := ⟨_, (β).apply_symm_apply q⟩
  let includeBoundary := @Sigma.mk ι (fun j ↦ ↥((B).boundary (M j))) i
  let e : ↥((B).boundary (M i)) × D → ↥((B).boundary (Σ i, M i)) × D :=
    Prod.map ((β) ∘ includeBoundary) id
  have he : IsLocalDiffeomorph J J k e :=
    IsLocalDiffeomorph.prodMap
      (fun y ↦ (isLocalDiffeomorph_sigmaMk i y).comp _ _ ((β).isLocalDiffeomorph _))
      (Diffeomorph.refl (𝓡∂ 1) D k).isLocalDiffeomorph
  have h : sigmaFun c ∘ e = Sigma.mk i ∘ c i :=
    funext fun p ↦ sigmaFun_mk c i p.1 p.2
  exact IsLocalDiffeomorphAt.of_comp_right (e := e) (x := (x, t))
    (h ▸ ((c i).isLocalDiffeomorph (x, t)).comp _ _
      (isLocalDiffeomorph_sigmaMk i _))
    (he (x, t))

/-- The disjoint union of smooth collars is a smooth collar of the disjoint union. -/
def sigma : SmoothCollar n k (Σ i, M i) where
  toFun := sigmaFun c
  isLocalDiffeomorph' := isLocalDiffeomorph_sigmaFun c
  injective' := by
    rintro ⟨p, t⟩ ⟨q, s⟩ hpq
    obtain ⟨⟨i, x⟩, rfl⟩ : ∃ y, (β) y = p := ⟨_, (β).apply_symm_apply p⟩
    obtain ⟨⟨j, y⟩, rfl⟩ : ∃ y, (β) y = q := ⟨_, (β).apply_symm_apply q⟩
    rw [sigmaFun_mk, sigmaFun_mk] at hpq
    have hij : i = j := congrArg Sigma.fst hpq
    subst j
    have hxy := (c i).injective (Sigma.mk.inj hpq).2.eq
    exact congrArg (fun z : ↥((B).boundary (M i)) × D ↦ ((β) ⟨i, z.1⟩, z.2)) hxy
  apply_zero' q := by
    obtain ⟨⟨i, x⟩, rfl⟩ : ∃ y, (β) y = q := ⟨_, (β).apply_symm_apply q⟩
    rw [sigmaFun_mk, (c i).apply_zero, coe_boundarySigmaDiffeomorph]

/-- At a boundary point in a given component, the disjoint union collar uses that collar. -/
@[simp]
theorem sigma_apply_mk (i : ι) (x : (B).boundary (M i)) (t : D) :
    sigma c (β ⟨i, x⟩, t) = ⟨i, c i (x, t)⟩ :=
  sigmaFun_mk c i x t

end TauCeti.SmoothCollar
