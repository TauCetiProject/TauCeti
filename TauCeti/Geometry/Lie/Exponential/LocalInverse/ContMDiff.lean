/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smoothness of the local logarithm near the identity

The local logarithm `mulInvariantLog` of a finite-dimensional real Lie group is smooth at the
identity (`contMDiffAt_mulInvariantLog_one`). This file upgrades that to smoothness at every point
of a neighbourhood of the identity, which is what is needed to show that maps built from the
logarithm, such as the local group law `(x, y) ↦ log (exp x * exp y)` in exponential coordinates,
are smooth on an open set and not only at one point.

The exponential is a smooth local diffeomorphism at zero
(`isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero`); its inverse is smooth on an open
neighbourhood of the identity, and it agrees with the logarithm near the identity because the
logarithm inverts the exponential near zero.

## Main results

* `eventually_contMDiffAt_mulInvariantLog`: the local logarithm is smooth at every point of a
  neighbourhood of the identity.
-/

public section

open Filter Manifold
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The tangent-valued local logarithm is smooth at every point of a neighbourhood of the
identity. -/
theorem eventually_contMDiffAt_mulInvariantLog :
    ∀ᶠ g in 𝓝 (1 : G), ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) g := by
  obtain ⟨Φ, h0, -, hΦ⟩ := (isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero
    (I := I) (G := G)).exists_partialDiffeomorph_eqOn univ_mem
  have h1 : Φ 0 = 1 := (hΦ h0).symm.trans mulInvariantExp_zero
  have htarget : (1 : G) ∈ Φ.target := h1 ▸ Φ.map_source h0
  have hsymm : Φ.toPartialEquiv.symm 1 = 0 := h1 ▸ Φ.left_inv h0
  have hcont : ContinuousAt Φ.toPartialEquiv.symm 1 :=
    Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds htarget)
  -- Near the identity the logarithm agrees with the smooth inverse of the exponential.
  have hloc : (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) =ᶠ[𝓝 1]
      Φ.toPartialEquiv.symm := by
    have ht : Tendsto Φ.toPartialEquiv.symm (𝓝 1) (𝓝 0) := hsymm ▸ hcont.tendsto
    have h := ht.eventually (eventually_mulInvariantLog_exp (I := I) (G := G))
    filter_upwards [h, Φ.open_target.mem_nhds htarget] with g hg hgt
    have hexp : mulInvariantExp (I := I) (G := G) (Φ.toPartialEquiv.symm g) = g :=
      (hΦ (Φ.map_target hgt)).trans (Φ.right_inv hgt)
    rwa [hexp] at hg
  filter_upwards [hloc.eventuallyEq_nhds, Φ.open_target.mem_nhds htarget] with g hg hgt
  exact ((Φ.contMDiffOn_invFun g hgt).contMDiffAt
    (Φ.open_target.mem_nhds hgt)).congr_of_eventuallyEq hg
