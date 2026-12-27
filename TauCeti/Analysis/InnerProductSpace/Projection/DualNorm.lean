/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# Dual norm of a restricted inner product

A uniform bound on the inner product with vectors in a subspace is equivalent to the
same bound on the norm of the orthogonal projection onto that subspace. Over `ℝ`, the supremum of
`⟪g, u⟫` over the unit sphere of a subspace `L` is the norm of the orthogonal projection of `g`
onto `L` (`Submodule.iSup_inner_inter_sphere`). For `L = ⊤` this is the supremum `‖g‖` of
`⟪g, u⟫` over the unit sphere (`TauCeti.iSup_sphere_inner_eq_norm`). Hence for a family `y i`, the
supremum of `⟪v, y i⟫` over all indices `i` and unit vectors `v` is the supremum of `‖y i‖`
(`TauCeti.iSup_prod_sphere_inner_eq_iSup_norm`).
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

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

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On the unit sphere of a subspace `L`, the supremum of `⟪g, u⟫` is the length of the
orthogonal projection of `g` onto `L`. It is attained at `P_L g / ‖P_L g‖`, or at any unit vector
of `L` when `P_L g = 0`. For `L = ⊥` both sides are `0`. -/
theorem iSup_inner_inter_sphere (L : Submodule ℝ F) [L.HasOrthogonalProjection] (g : F) :
    ⨆ u : ((L : Set F) ∩ Metric.sphere 0 1 : Set F), ⟪g, (u : F)⟫ =
      ‖L.orthogonalProjectionOnto g‖ := by
  rcases eq_or_ne L ⊥ with rfl | hL
  · have : IsEmpty (((⊥ : Submodule ℝ F) : Set F) ∩ Metric.sphere 0 1 : Set F) :=
      ⟨fun ⟨u, hu, hs⟩ ↦ by simp_all⟩
    simp
  set p := L.orthogonalProjectionOnto g
  have hinner : ∀ u ∈ L, ⟪g, u⟫ = ⟪(p : F), u⟫ := fun u hu ↦ by
    simpa only [coe_inner] using
      (inner_orthogonalProjectionOnto_eq_of_mem_right (⟨u, hu⟩ : L) g).symm
  -- A unit vector of `L` where the supremum is attained.
  obtain ⟨u₀, hu₀L, hu₀⟩ : ∃ u₀ ∈ L, ‖u₀‖ = 1 ∧ ⟪g, u₀⟫ = ‖p‖ := by
    by_cases hp : p = 0
    · obtain ⟨v, hvL, hv⟩ := exists_mem_ne_zero_of_ne_bot hL
      refine ⟨‖v‖⁻¹ • v, L.smul_mem _ hvL, norm_smul_inv_norm hv, ?_⟩
      rw [hinner _ (L.smul_mem _ hvL), hp]
      simp
    · have hp' : (p : F) ≠ 0 := by simpa using hp
      refine ⟨‖(p : F)‖⁻¹ • (p : F), L.smul_mem _ p.property, norm_smul_inv_norm hp', ?_⟩
      rw [hinner _ (L.smul_mem _ p.property), real_inner_comm,
        TauCeti.real_inner_inv_norm_smul_self, norm_coe]
  have hmax : IsMaxOn (fun u ↦ ⟪g, u⟫) ((L : Set F) ∩ Metric.sphere 0 1) u₀ := by
    rintro u ⟨huL, hu⟩
    calc ⟪g, u⟫ = ⟪(p : F), u⟫ := hinner u huL
      _ ≤ ‖(p : F)‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ⟪g, u₀⟫ := by rw [mem_sphere_zero_iff_norm.1 hu, mul_one, norm_coe, hu₀.2]
  have hmem : u₀ ∈ (L : Set F) ∩ Metric.sphere 0 1 := ⟨hu₀L, mem_sphere_zero_iff_norm.2 hu₀.1⟩
  exact (hmax.iSup_eq hmem).trans hu₀.2

end Real

end Submodule

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On the unit sphere of a real inner product space, the supremum of `⟪g, u⟫` is `‖g‖`. In the
zero space the sphere is empty and both sides are `0`. -/
theorem iSup_sphere_inner_eq_norm (g : F) : ⨆ u : Metric.sphere (0 : F) 1, ⟪g, (u : F)⟫ = ‖g‖ := by
  have hS : ((⊤ : Submodule ℝ F) : Set F) ∩ Metric.sphere 0 1 = Metric.sphere 0 1 := by simp
  rw [← hS]
  exact (Submodule.iSup_inner_inter_sphere ⊤ g).trans
    (Submodule.norm_orthogonalProjectionOnto_apply ⊤ Submodule.mem_top)

/-- For a family `y` of vectors, the supremum of `⟪v, y i⟫` over indices `i` and unit vectors `v`
is the supremum of `‖y i‖`. If the norms are unbounded, both sides are `0`, and so they are for an
empty index type. -/
theorem iSup_prod_sphere_inner_eq_iSup_norm {ι : Type*} (y : ι → F) :
    ⨆ p : ι × Metric.sphere (0 : F) 1, ⟪(p.2 : F), y p.1⟫ = ⨆ i, ‖y i‖ := by
  by_cases hb : BddAbove (Set.range fun p : ι × Metric.sphere (0 : F) 1 ↦ ⟪(p.2 : F), y p.1⟫)
  · rw [ciSup_prod hb]
    exact iSup_congr fun i ↦ by
      simpa only [real_inner_comm (y i)] using iSup_sphere_inner_eq_norm (y i)
  -- Bounded norms would bound the inner products, so both families are unbounded.
  have hy : ¬BddAbove (Set.range fun i ↦ ‖y i‖) := by
    rintro ⟨B, hB⟩
    refine hb ⟨B, Set.forall_mem_range.2 fun p ↦ (real_inner_le_norm _ _).trans ?_⟩
    rw [mem_sphere_zero_iff_norm.1 p.2.property, one_mul]
    exact hB (Set.mem_range_self p.1)
  rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hy]

end TauCeti
