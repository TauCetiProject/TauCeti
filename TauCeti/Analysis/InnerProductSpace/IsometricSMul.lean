/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Isometric linear actions on inner product spaces

An action on a real or complex inner product space by isometries commuting with the scalars
preserves the inner product, `⟪g • u, g • w⟫ = ⟪u, w⟫`, since each element acts by a linear
isometry, and conversely. This is the invariance hypothesis under which the inner product induces
fibre metrics on associated vector bundles, and under which a Lie group acts infinitesimally by
skew-adjoint maps.

## Main results

* `TauCeti.inner_smul_smul_of_isIsometricSMul`: an isometric linear action preserves the inner
  product.
* `TauCeti.isIsometricSMul_iff_inner_smul_smul`: conversely, a linear action preserving the inner
  product is isometric.
* `TauCeti.isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul`: the same, for the inner
  product as a continuous real bilinear map.
-/

public section

namespace TauCeti

/-- **Isometric linear actions preserve the inner product.** If `M` acts on a real or complex inner
product space by isometries commuting with the scalars, then `⟪g • u, g • w⟫ = ⟪u, w⟫`. -/
@[simp]
theorem inner_smul_smul_of_isIsometricSMul {𝕜 V M : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [DistribSMul M V] [SMulCommClass M 𝕜 V] [IsIsometricSMul M V]
    (g : M) (u w : V) :
    inner 𝕜 (g • u) (g • w) = inner 𝕜 u w := by
  -- Each element of `M` acts by a `𝕜`-linear isometry, which preserves the inner product.
  have hnorm (v : V) : ‖DistribSMul.toLinearMap 𝕜 V g v‖ = ‖v‖ :=
    (isometry_smul V g).norm_map_of_map_zero (smul_zero g) v
  exact (LinearMap.norm_map_iff_inner_map_map _).mp hnorm u w

/-- **Isometric linear actions are those preserving the inner product.** An action on a real or
complex inner product space commuting with the scalars is by isometries exactly when
`⟪g • u, g • w⟫ = ⟪u, w⟫` for all `g`, `u` and `w`. -/
theorem isIsometricSMul_iff_inner_smul_smul {𝕜 V M : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [DistribSMul M V] [SMulCommClass M 𝕜 V] :
    IsIsometricSMul M V ↔ ∀ (g : M) (u w : V), inner 𝕜 (g • u) (g • w) = inner 𝕜 u w := by
  refine ⟨fun _ ↦ inner_smul_smul_of_isIsometricSMul, fun h ↦ ⟨fun g ↦ ?_⟩⟩
  -- Preserving the inner product, `g` acts by a linear map preserving the norm.
  exact AddMonoidHomClass.isometry_of_norm (DistribSMul.toLinearMap 𝕜 V g)
    ((LinearMap.norm_map_iff_inner_map_map _).mpr (h g))

/-- **Isometric linear actions preserve the real bilinear inner product.** The inner product of a
real or complex inner product space, as a continuous `ℝ`-bilinear map, is invariant under an action
by isometries commuting with the scalars. This is the invariance hypothesis taken by
`ContinuousLinearMap.apply_fundamentalLinearMap_left` and `TauCeti.AssociatedBundle.bilinMap_mk`. -/
theorem isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul {𝕜 V M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [DistribSMul M V] [SMulCommClass M 𝕜 V] [IsIsometricSMul M V] (g : M) (u w : V) :
    (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := V)).toContinuousLinearMap (g • u) (g • w) =
      (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := V)).toContinuousLinearMap u w := by
  simp

end TauCeti
