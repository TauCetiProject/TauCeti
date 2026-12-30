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
preserves the inner product, `⟪g • u, g • w⟫ = ⟪u, w⟫`, by polarization, and conversely; neither
direction needs the action to be additive or the norm to be definite. This is the invariance
hypothesis under which the inner product induces fibre metrics on associated vector bundles, and
under which a Lie group acts infinitesimally by skew-adjoint maps.

## Main results

* `TauCeti.inner_smul_smul_of_isIsometricSMul`: an isometric action commuting with the scalars
  preserves the inner product.
* `TauCeti.isIsometricSMul_iff_inner_smul_smul`: conversely, an action commuting with the scalars
  and preserving the inner product is isometric.
* `TauCeti.isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul`: the same, for the inner
  product as a continuous real bilinear map.
-/

public section

namespace TauCeti

/-- **Isometric actions commuting with the scalars preserve the inner product.** If `M` acts on a
real or complex inner product space, whose norm may be a seminorm, by isometries commuting with the
scalars, then `⟪g • u, g • w⟫ = ⟪u, w⟫`. The action is not assumed to be additive. -/
@[simp]
theorem inner_smul_smul_of_isIsometricSMul {𝕜 V M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [SMul M V] [SMulCommClass M 𝕜 V] [IsIsometricSMul M V]
    (g : M) (u w : V) :
    inner 𝕜 (g • u) (g • w) = inner 𝕜 u w := by
  -- An element of `M` commutes with the scalar `0`, so it fixes the origin and preserves the norm.
  have h0 : g • (0 : V) = 0 := by simpa using smul_comm g (0 : 𝕜) (0 : V)
  have hnorm (v : V) : ‖g • v‖ = ‖v‖ := by simpa [h0] using dist_smul g v 0
  -- By polarization it preserves the real part of the inner product, and the imaginary part is
  -- the real part for `I • w`, up to sign.
  have hre (v : V) : RCLike.re (inner 𝕜 (g • u) (g • v)) = RCLike.re (inner 𝕜 u v) := by
    rw [re_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      re_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      ← dist_eq_norm (g • u), dist_smul, dist_eq_norm, hnorm, hnorm]
  refine RCLike.ext (hre w) ?_
  have hI := hre ((RCLike.I : 𝕜) • w)
  rwa [smul_comm g, inner_smul_right, inner_smul_right, RCLike.I_mul_re, RCLike.I_mul_re,
    neg_inj] at hI

/-- **Isometric actions are those preserving the inner product.** An action on a real or
complex inner product space, whose norm may be a seminorm, commuting with the scalars is by
isometries exactly when `⟪g • u, g • w⟫ = ⟪u, w⟫` for all `g`, `u` and `w`. The action is not
assumed to be additive. -/
theorem isIsometricSMul_iff_inner_smul_smul {𝕜 V M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [SMul M V] [SMulCommClass M 𝕜 V] :
    IsIsometricSMul M V ↔ ∀ (g : M) (u w : V), inner 𝕜 (g • u) (g • w) = inner 𝕜 u w := by
  refine ⟨fun _ ↦ inner_smul_smul_of_isIsometricSMul, fun h ↦ ⟨fun g ↦ ?_⟩⟩
  -- The distance is determined by the inner products of the two vectors.
  refine Isometry.of_dist_eq fun u w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), h]
  simp only [norm_sq_eq_re_inner (𝕜 := 𝕜), h]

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
