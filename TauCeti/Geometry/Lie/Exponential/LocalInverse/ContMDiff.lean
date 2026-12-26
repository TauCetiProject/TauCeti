/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.LocalInverse

/-!
# Smoothness of the local logarithm near the identity

The local logarithm `mulInvariantLog` of a finite-dimensional real Lie group is smooth at the
identity (`contMDiffAt_mulInvariantLog_one`). This file upgrades that to smoothness at every point
of a neighbourhood of the identity.

The exponential is a smooth local diffeomorphism at zero
(`isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero`); its local inverse is smooth on an open
neighbourhood of the identity, and it agrees with the logarithm near the identity because the
logarithm inverts the exponential near zero.

## Main results

* `eventually_contMDiffAt_mulInvariantLog`: the local logarithm is smooth at every point of a
  neighbourhood of the identity.
-/
public section

noncomputable section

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
  set hd := isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := I) (G := G)
  have h1 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  have hsrc : hd.localInverse.source ∈ 𝓝 (1 : G) :=
    h1 ▸ hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
  have ht : Tendsto hd.localInverse (𝓝 1) (𝓝 0) := by
    have h := hd.continuousAt_localInverse.tendsto
    rwa [hd.localInverse_left_inv hd.localInverse_mem_target, h1] at h
  -- Near the identity the logarithm agrees with the smooth local inverse of the exponential.
  have hloc : (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) =ᶠ[𝓝 1]
      hd.localInverse := by
    filter_upwards [ht.eventually (eventually_mulInvariantLog_exp (I := I) (G := G)), hsrc]
      with g hg hgs
    rwa [show mulInvariantExp (I := I) (G := G) (hd.localInverse g) = g from
      hd.localInverse_right_inv hgs] at hg
  filter_upwards [hloc.eventuallyEq_nhds, hsrc] with g hg hgs
  exact (hd.contMDiffOn_localInverse.contMDiffAt
    (hd.localInverse_open_source.mem_nhds hgs)).congr_of_eventuallyEq hg
