/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Projection onto a subspace enlarged by finitely many vectors

Let `W` be a subspace of an inner product space `E` and `s` a set of vectors. A vector `y` is
orthogonal to `W ⊔ span s` exactly when it is orthogonal to `W` and to every vector of `s`
(`Submodule.mem_orthogonal_sup_span_iff`).

In a finite-dimensional real inner product space, the projection onto `K = W ⊔ span {aᵢ | i ∈ N}`
is controlled by the projection onto `W` and the pairings with the `aᵢ`: there is `C` with
`‖P_K y‖² ≤ C (‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²)` for all `y`
(`Submodule.exists_sq_norm_starProjection_sup_span_le`). Equivalently, the quadratic form
`‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²` is positive definite on `K`.

## Main results

* `Submodule.mem_orthogonal_sup_span_iff`: membership in `(W ⊔ span s)ᗮ`.
* `Submodule.exists_sq_norm_starProjection_sup_span_le`: the coercivity bound on
  `W ⊔ span {aᵢ | i ∈ N}`.
-/

public section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Submodule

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
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_⟩
    · have : W.starProjection (K.starProjection y) = W.starProjection y := by
        simpa using congrArg (· y) (starProjection_comp_starProjection_of_le
          (le_sup_left : W ≤ K))
      rw [hL1, this]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _))
    · have hai : a i ∈ K := le_sup_right (α := Submodule ℝ E)
        (subset_span ⟨i, i.property, rfl⟩)
      have : ⟪a i, K.starProjection y⟫ = ⟪y, a i⟫ := by
        rw [← inner_starProjection_left_eq_right, (starProjection_eq_self_iff).2 hai,
          real_inner_comm]
      rw [hL2, this, Real.norm_eq_abs]
      exact Real.abs_le_sqrt <| (single_le_sum (f := fun j ↦ ⟪y, a j⟫ ^ 2)
        (fun _ _ ↦ sq_nonneg _) i.property).trans (le_add_of_nonneg_left (sq_nonneg _))
  calc ‖K.starProjection y‖ ^ 2 ≤ ((C₀ : ℝ) * √q) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hy.trans (by gcongr)) 2
    _ = (C₀ : ℝ) ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]

end Submodule
