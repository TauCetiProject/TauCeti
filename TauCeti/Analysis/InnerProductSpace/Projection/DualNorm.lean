/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Dual norm of a restricted inner product

A uniform bound on the inner product with vectors in a subspace is equivalent to the
same bound on the norm of the orthogonal projection onto that subspace. Over `ℝ`, the bound is
attained: the supremum of `⟪x, u⟫` over the unit vectors `u` of a subspace `K` is `‖P_K x‖`
(`Submodule.iSup_inner_inter_sphere_eq_norm_starProjection`). This is the support function of the
unit sphere of `K`, which computes the Gaussian width of that sphere.
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Pairing with `x` after projection onto `K` vanishes identically exactly when
`x` is orthogonal to `K`. -/
@[simp]
theorem innerSL_comp_starProjection_eq_zero_iff (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] {x : E} :
    (innerSL 𝕜 x).comp K.starProjection = 0 ↔ x ∈ Kᗮ := by
  rw [ContinuousLinearMap.ext_iff, ← K.starProjection_apply_eq_zero_iff]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
    ← inner_starProjection_left_eq_right]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h _), fun h y ↦ by rw [h, inner_zero_left]⟩

/-- The norm of the projection of `x` onto `K` is at most `c` exactly when the inner product
with `x` has norm at most `c ‖u‖` for every `u ∈ K`. -/
theorem norm_starProjection_le_iff_forall_norm_inner_le (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (x : E) {c : ℝ} (hc : 0 ≤ c) :
    ‖K.starProjection x‖ ≤ c ↔ ∀ u ∈ K, ‖⟪u, x⟫_𝕜‖ ≤ c * ‖u‖ := by
  -- The projection is the Riesz representative of the inner-product functional on `K`, so the
  -- bound is the operator-norm bound `‖⟪P_K x, u⟫‖ ≤ c ‖u‖` on `K`, and `⟪P_K x, u⟫ = ⟪x, u⟫`.
  rw [starProjection_apply, norm_coe, ← innerSL_apply_norm 𝕜,
    ContinuousLinearMap.opNorm_le_iff hc, Subtype.forall]
  simp only [innerSL_apply_apply, inner_orthogonalProjectionOnto_eq_of_mem_right, ← norm_coe,
    norm_inner_symm x]

/-- For nested subspaces `S ≤ L` and any vector `m`, the pairings of `P_L x - m` with `S` are
uniformly bounded, `‖⟪u, P_L x - m⟫‖ ≤ c ‖u‖` for all `u ∈ S`, exactly when
`‖P_S (x - m)‖ ≤ c`. In statistical terms, with `L` the fitted subspace, `S ≤ L` a contrast
subspace and `m` a hypothesised mean, the error of the fit `P_L x` has the same contrast bound as
the original error `x - m`. -/
theorem forall_norm_inner_starProjection_sub_le_iff (S : Submodule 𝕜 E) {L : Submodule 𝕜 E}
    [S.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hSL : S ≤ L) (x m : E)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ u ∈ S, ‖⟪u, L.starProjection x - m⟫_𝕜‖ ≤ c * ‖u‖) ↔
      ‖S.starProjection (x - m)‖ ≤ c := by
  rw [← S.norm_starProjection_le_iff_forall_norm_inner_le _ hc, map_sub, map_sub]
  have h := congrArg (fun f : E →L[𝕜] E ↦ f x)
    (Submodule.starProjection_comp_starProjection_of_le hSL)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]

/-- For a real subspace `K`, the supremum of `⟪x, u⟫` over the unit vectors `u` of `K` is the norm
of the orthogonal projection of `x` onto `K`. The supremum is over the subtype; for `K ≠ ⊥` it is
attained, at the normalized projection when that is nonzero, and for `K = ⊥` both sides are `0`. -/
theorem iSup_inner_inter_sphere_eq_norm_starProjection {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K : Submodule ℝ F) [K.HasOrthogonalProjection] (x : F) :
    ⨆ u : ((K : Set F) ∩ Metric.sphere 0 1 : Set F), ⟪x, (u : F)⟫_ℝ = ‖K.starProjection x‖ := by
  set p := K.starProjection x
  have hpK : p ∈ K := K.starProjection_apply_mem x
  rcases eq_or_ne K ⊥ with rfl | hK
  · have : IsEmpty (((⊥ : Submodule ℝ F) : Set F) ∩ Metric.sphere 0 1 : Set F) :=
      ⟨fun ⟨u, hu, hs⟩ ↦ by simp_all⟩
    rw [Real.iSup_of_isEmpty, (Submodule.mem_bot ℝ).1 hpK, norm_zero]
  -- Against a vector of `K`, `x` pairs as its projection does.
  have hinner : ∀ u ∈ K, ⟪x, u⟫_ℝ = ⟪p, u⟫_ℝ := fun u hu ↦ by
    rw [← sub_eq_zero, ← inner_sub_left, K.starProjection_inner_eq_zero x u hu]
  -- A unit vector of `K` at which the supremum is attained.
  obtain ⟨u₀, hu₀K, hu₀, hpu₀⟩ : ∃ u ∈ K, ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = ‖p‖ := by
    by_cases hp : p = 0
    · obtain ⟨v, hvK, hv⟩ := K.exists_mem_ne_zero_of_ne_bot hK
      exact ⟨‖v‖⁻¹ • v, K.smul_mem _ hvK, norm_smul_inv_norm hv, by simp [hp]⟩
    · refine ⟨‖p‖⁻¹ • p, K.smul_mem _ hpK, norm_smul_inv_norm hp, ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hp)]
  have hle : ∀ u : ((K : Set F) ∩ Metric.sphere 0 1 : Set F), ⟪x, (u : F)⟫_ℝ ≤ ‖p‖ := by
    rintro ⟨u, huK, hu⟩
    rw [mem_sphere_zero_iff_norm] at hu
    simpa [hinner u huK, hu] using real_inner_le_norm p u
  have hmem : u₀ ∈ (K : Set F) ∩ Metric.sphere 0 1 := ⟨hu₀K, mem_sphere_zero_iff_norm.2 hu₀⟩
  have : Nonempty ((K : Set F) ∩ Metric.sphere 0 1 : Set F) := ⟨⟨u₀, hmem⟩⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← hpu₀, ← hinner u₀ hu₀K]
  exact le_ciSup (f := fun u : ((K : Set F) ∩ Metric.sphere 0 1 : Set F) ↦ ⟪x, (u : F)⟫_ℝ)
    ⟨‖p‖, Set.forall_mem_range.2 hle⟩ ⟨u₀, hmem⟩

end Submodule
