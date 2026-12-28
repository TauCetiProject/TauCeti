/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Restricting local diffeomorphisms to the boundary

A `C^k` local diffeomorphism `f : M → N` of manifolds modelled on the half-space `𝓡∂ (n + 1)`
sends boundary points to boundary points and interior points to interior points. Its restriction
`∂M → ∂N` is again a `C^k` local diffeomorphism, for the canonical manifold structures of the
boundaries. This applies in particular to the inclusion of an open subset. For a diffeomorphism the
restriction is `Diffeomorph.restrictBoundary`.

No condition on `k` is needed to detect the boundary, by its topological invariance.

## Main definitions

* `IsLocalDiffeomorph.restrictBoundary`: the restriction `∂M → ∂N` of a local diffeomorphism.

## Main results

* `IsLocalDiffeomorphAt.mem_boundary_iff`: a local diffeomorphism preserves boundary points, at
  every regularity.
* `IsLocalDiffeomorph.isLocalDiffeomorph_restrictBoundary`: the restriction to the boundaries is a
  local diffeomorphism.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {k : ℕ∞ω} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  {f : M → N}

/-- **Local diffeomorphisms preserve the boundary**, at every regularity: a map which is a local
diffeomorphism at `x` sends `x` to the boundary exactly when `x` is a boundary point. -/
theorem IsLocalDiffeomorphAt.mem_boundary_iff {x : M}
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f x) :
    f x ∈ (𝓡∂ (n + 1)).boundary N ↔ x ∈ (𝓡∂ (n + 1)).boundary M := by
  obtain ⟨Φ, hx, -, hfΦ⟩ := hf.exists_partialDiffeomorph_eqOn Filter.univ_mem
  rw [hfΦ hx]
  exact (Φ.toOpenPartialHomeomorph.isBoundaryPoint_iff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) rfl hx).symm

namespace IsLocalDiffeomorph

/-- **The restriction of a local diffeomorphism to the boundaries.** -/
def restrictBoundary (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f)
    (x : (𝓡∂ (n + 1)).boundary M) : (𝓡∂ (n + 1)).boundary N :=
  ⟨f x, (hf x).mem_boundary_iff.2 x.property⟩

variable (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f)

/-- The restriction to the boundaries has the values of the local diffeomorphism. -/
@[simp]
theorem coe_restrictBoundary_apply (x : (𝓡∂ (n + 1)).boundary M) :
    (hf.restrictBoundary x : N) = f x :=
  (rfl)

/-- The restriction of a local diffeomorphism to the boundaries is `C^k`. -/
theorem contMDiff_restrictBoundary : ContMDiff (𝓡 n) (𝓡 n) k hf.restrictBoundary :=
  TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2 hf.contMDiff.comp_subtypeVal_boundary

/-- **The restriction of a local diffeomorphism to the boundaries is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_restrictBoundary :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k hf.restrictBoundary := by
  classical
  intro x
  obtain ⟨Φ, hx, -, hfΦ⟩ := (hf x).exists_partialDiffeomorph_eqOn Filter.univ_mem
  -- The inverse of `Φ` sends the boundary points of its target to boundary points.
  have hΦ {z : N} (hz : z ∈ Φ.target) (hzb : z ∈ (𝓡∂ (n + 1)).boundary N) :
      Φ.symm z ∈ (𝓡∂ (n + 1)).boundary M :=
    (Φ.symm.isLocalDiffeomorphAt _ _ _ hz).mem_boundary_iff.2 hzb
  let inv (z : (𝓡∂ (n + 1)).boundary N) : (𝓡∂ (n + 1)).boundary M :=
    if hz : (z : N) ∈ Φ.target then ⟨Φ.symm z, hΦ hz z.property⟩ else x
  have hinv {z : (𝓡∂ (n + 1)).boundary N} (hz : (z : N) ∈ Φ.target) : (inv z : M) = Φ.symm z := by
    simp only [inv, dite_eq_left hz]
  refine PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) k
    { toFun := hf.restrictBoundary
      invFun := inv
      source := Subtype.val ⁻¹' Φ.source
      target := Subtype.val ⁻¹' Φ.target
      map_source' := fun y hy ↦ ?_
      map_target' := fun z hz ↦ ?_
      left_inv' := fun y hy ↦ Subtype.ext ?_
      right_inv' := fun z hz ↦ Subtype.ext ?_
      open_source := Φ.open_source.preimage continuous_subtypeVal
      open_target := Φ.open_target.preimage continuous_subtypeVal
      contMDiffOn_toFun := hf.contMDiff_restrictBoundary.contMDiffOn
      contMDiffOn_invFun := fun z hz ↦ ?_ } hx
  · rw [mem_preimage, coe_restrictBoundary_apply, hfΦ hy]
    exact Φ.map_source hy
  · rw [mem_preimage, hinv hz]
    exact Φ.map_target hz
  · have hy' : (hf.restrictBoundary y : N) ∈ Φ.target := by
      rw [coe_restrictBoundary_apply, hfΦ hy]
      exact Φ.map_source hy
    rw [hinv hy', coe_restrictBoundary_apply, hfΦ hy]
    exact Φ.left_inv hy
  · have hz' : (inv z : M) ∈ Φ.source := by
      rw [hinv hz]
      exact Φ.map_target hz
    rw [coe_restrictBoundary_apply, hfΦ hz', hinv hz]
    exact Φ.right_inv hz
  · refine TauCeti.contMDiffWithinAt_iff_comp_subtypeVal_boundary.2 ?_
    exact (Φ.contMDiffOn_invFun.comp TauCeti.contMDiff_subtypeVal_boundary.contMDiffOn
      (fun _ h ↦ h) z hz).congr (fun w hw ↦ hinv hw) (hinv hz)

end IsLocalDiffeomorph
