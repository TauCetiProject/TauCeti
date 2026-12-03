/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Group.Prod

/-!
# Projection onto a subspace enlarged by finitely many vectors

Let `W` be a subspace of an inner product space `E` and `s` a set of vectors. A vector `y` is
orthogonal to `W ⊔ span s` exactly when it is orthogonal to `W` and to every vector of `s`
(`Submodule.mem_orthogonal_sup_span_iff`). In any normed space, adjoining one vector absorbs
a deterministic shift: `‖a‖ dist(y, W ⊔ span {a⁻¹ • u}) ≤ dist(u + a • y, W)`
(`Submodule.norm_mul_infDist_sup_span_singleton_le_infDist_add_smul`). Adjoining a finite
family to `W` lowers the dimension of `Wᗮ` by at most the number of vectors
(`Submodule.finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span`).

In a finite-dimensional real inner product space, the projection onto `K = W ⊔ span {aᵢ | i ∈ N}`
is controlled by the projection onto `W` and the pairings with the `aᵢ`: there is `C` with
`‖P_K y‖² ≤ C (‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²)` for all `y`
(`Submodule.exists_sq_norm_starProjection_sup_span_le`). Equivalently, the quadratic form
`‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²` is positive definite on `K`.

## Main results

* `Submodule.mem_orthogonal_sup_span_iff`: membership in `(W ⊔ span s)ᗮ`.
* `Submodule.norm_mul_infDist_sup_span_singleton_le_infDist_add_smul`: the distance of a shifted
  and rescaled vector to `W` dominates the distance to `W ⊔ span {a⁻¹ • u}`.
* `Submodule.finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span`:
  `finrank (W ⊔ span (range v))ᗮ ≥ finrank Wᗮ - card ι` for a finite family `v : ι → E`. In a
  finite-dimensional space these finranks are codimensions, so adjoining `v` lowers the
  codimension of `W` by at most `card ι`.
* `Submodule.exists_sq_norm_starProjection_sup_span_le`: the coercivity bound on
  `W ⊔ span {aᵢ | i ∈ N}`.
-/

public section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Submodule

section NormedSpace

open scoped Pointwise

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Adjoining one vector to a subspace absorbs a deterministic shift: the distance from
`u + a • y` to `W` is at least `‖a‖` times the distance from `y` to `W ⊔ span {a⁻¹ • u}`. -/
theorem norm_mul_infDist_sup_span_singleton_le_infDist_add_smul (W : Submodule 𝕜 E)
    (u y : E) (a : 𝕜) :
    ‖a‖ * Metric.infDist y (W ⊔ span 𝕜 {a⁻¹ • u} : Submodule 𝕜 E) ≤
      Metric.infDist (u + a • y) W := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Metric.infDist_nonneg]
  -- Rescale by `a⁻¹`, which maps `W` onto itself.
  have hscale : Metric.infDist (u + a • y) W = ‖a‖ * Metric.infDist (a⁻¹ • u + y) W := by
    rw [← _root_.infDist_smul₀, ← coe_pointwise_smul, smul_eq_self_of_isUnit ha.isUnit,
      smul_add, smul_inv_smul₀ ha]
  rw [hscale]
  gcongr
  -- Each point `p` of `W` gives the point `p - a⁻¹ • u` of the enlarged subspace.
  refine (Metric.le_infDist ⟨0, W.zero_mem⟩).2 fun p hp ↦ ?_
  have hmem : p - a⁻¹ • u ∈ W ⊔ span 𝕜 {a⁻¹ • u} :=
    sub_mem (mem_sup_left hp) (mem_sup_right (subset_span rfl))
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel

end NormedSpace

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A vector is orthogonal to `W ⊔ span s` exactly when it is orthogonal to `W` and to every
vector of `s`. -/
theorem mem_orthogonal_sup_span_iff {W : Submodule 𝕜 E} {s : Set E} {y : E} :
    y ∈ (W ⊔ span 𝕜 s)ᗮ ↔ y ∈ Wᗮ ∧ ∀ u ∈ s, ⟪y, u⟫_𝕜 = 0 := by
  rw [← inf_orthogonal, mem_inf, mem_orthogonal' (span 𝕜 s)]
  refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ h u (subset_span hu), fun h u hu ↦ ?_⟩
  have : span 𝕜 s ≤ (𝕜 ∙ y)ᗮ :=
    span_le.2 fun v hv ↦ mem_orthogonal_singleton_iff_inner_right.2 (h v hv)
  exact mem_orthogonal_singleton_iff_inner_right.1 (this hu)

/-- Adjoining a finite family `v` to a subspace `W` lowers the dimension of the orthogonal
complement by at most the number of vectors. -/
theorem finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span {ι : Type*} [Fintype ι]
    (W : Submodule 𝕜 E) (v : ι → E) :
    Module.finrank 𝕜 Wᗮ - Fintype.card ι ≤
      Module.finrank 𝕜 (W ⊔ span 𝕜 (Set.range v))ᗮ := by
  by_cases hW : FiniteDimensional 𝕜 Wᗮ
  swap
  · simp [Module.finrank_of_not_finite hW]
  -- The vectors of `Wᗮ` orthogonal to every `v i` form the kernel of a map to `ι → 𝕜`, and
  -- they lie in `(W ⊔ span 𝕜 (range v))ᗮ`.
  let f : Wᗮ →ₗ[𝕜] ι → 𝕜 := LinearMap.pi fun i ↦ (innerₛₗ 𝕜 (v i)).comp Wᗮ.subtype
  have hker : (LinearMap.ker f).map Wᗮ.subtype ≤ (W ⊔ span 𝕜 (Set.range v))ᗮ := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_orthogonal_sup_span_iff.2 ⟨x.property, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact inner_eq_zero_symm.1 (congr_fun hx i)
  have := finiteDimensional_of_le
    (orthogonal_le (le_sup_left (a := W) (b := span 𝕜 (Set.range v))))
  have h₁ := (Submodule.finrank_mono hker).trans_eq' (finrank_map_subtype_eq _ _)
  have h₂ := f.finrank_range_add_finrank_ker
  have h₃ := (LinearMap.range f).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at h₃
  omega

end RCLike

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the span `K` of a subspace `W` and of finitely many vectors `a i`, `i ∈ N`, of a
finite-dimensional real inner product space, the quadratic form `‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²`
dominates a multiple of `‖P_K y‖²`. -/
theorem exists_sq_norm_starProjection_sup_span_le (W : Submodule ℝ E) (a : ι → E)
    (N : Finset ι) :
    ∃ C, ∀ y : E, ‖(W ⊔ span ℝ (a '' N)).starProjection y‖ ^ 2 ≤
      C * (‖W.starProjection y‖ ^ 2 + ∑ i ∈ N, ⟪y, a i⟫ ^ 2) := by
  set K := W ⊔ span ℝ (a '' N)
  let L : K →ₗ[ℝ] E × (N → ℝ) :=
    LinearMap.prod (W.starProjection.toLinearMap ∘ₗ K.subtype)
      (LinearMap.pi fun i : N ↦ (innerSL ℝ (a i)).toLinearMap ∘ₗ K.subtype)
  have hL1 (z : K) : (L z).1 = W.starProjection (z : E) := by simp [L]
  have hL2 (z : K) (i : N) : (L z).2 i = ⟪a i, (z : E)⟫ := by simp [L]
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy ↦ ?_
    have h1 : W.starProjection (y : E) = 0 := by rw [← hL1, hy, Prod.fst_zero]
    have h2 (i : ι) (hi : i ∈ N) : ⟪a i, (y : E)⟫ = 0 := by
      rw [← hL2 y ⟨i, hi⟩, hy, Prod.snd_zero, Pi.zero_apply]
    have hyK : (y : E) ∈ Kᗮ := mem_orthogonal_sup_span_iff.2
      ⟨(starProjection_apply_eq_zero_iff W).1 h1, by
        rintro _ ⟨i, hi, rfl⟩
        rw [real_inner_comm]; exact h2 i hi⟩
    have : (y : E) ∈ K ⊓ Kᗮ := ⟨y.property, hyK⟩
    rw [inf_orthogonal_eq_bot, mem_bot] at this
    exact Subtype.ext this
  obtain ⟨C₀, -, hC₀⟩ := LinearMap.exists_antilipschitzWith L hL
  refine ⟨(C₀ : ℝ) ^ 2, fun y ↦ ?_⟩
  set q := ‖W.starProjection y‖ ^ 2 + ∑ i ∈ N, ⟪y, a i⟫ ^ 2
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hy := hC₀.le_mul_norm (map_zero L) ⟨K.starProjection y, K.starProjection_apply_mem y⟩
  have hLy : ‖L ⟨K.starProjection y, K.starProjection_apply_mem y⟩‖ ≤ √q := by
    refine Real.le_sqrt_of_sq_le ((Prod.norm_sq_le_norm_fst_sq_add_sum_norm_sq _).trans_eq ?_)
    have hW : W.starProjection (K.starProjection y) = W.starProjection y := by
      simpa using congrArg (· y) (starProjection_comp_starProjection_of_le (le_sup_left : W ≤ K))
    have ha (i : N) : ⟪a i, K.starProjection y⟫ = ⟪y, a i⟫ := by
      have hai : a i ∈ K := le_sup_right (α := Submodule ℝ E)
        (subset_span ⟨i, i.property, rfl⟩)
      rw [← inner_starProjection_left_eq_right, (starProjection_eq_self_iff).2 hai,
        real_inner_comm]
    simp only [hL1, hL2, hW, ha, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_coe_sort N fun i ↦ ⟪y, a i⟫ ^ 2]
  calc ‖K.starProjection y‖ ^ 2 ≤ ((C₀ : ℝ) * √q) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hy.trans (by gcongr)) 2
    _ = (C₀ : ℝ) ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]

end Submodule
