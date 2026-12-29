/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The skew-adjoint part of an endomorphism

For an endomorphism `S` of a real inner product space, the bilinear form
`(u, w) ↦ ⟪u, S w⟫ - ⟪w, S u⟫` is alternating, so it is determined by its values on pairs
`(b i, b j)` with `i < j` of vectors of any basis `b` indexed by a linearly ordered type
(`Module.Basis.inner_sub_inner_eq_of_forall_lt`, a case of `LinearMap.IsAlt.ext_basis`). These are
the strictly upper triangular entries of the matrix of twice the skew-adjoint part of `S`, when `b`
is orthonormal.

Near the identity, composing with a nontrivial isometric map changes the skew-adjoint part: if `A`
preserves the inner product, `T` and `T ∘ A` have the same skew-adjoint part, and
`‖T - 1‖ + ‖A - 1‖ / 2 < 1`, then `A = 1` (`ContinuousLinearMap.eq_one_of_inner_sub_inner_eq`).
-/

public section

open scoped InnerProductSpace

namespace Module.Basis

/-- If two endomorphisms `S` and `T` of a real inner product space have the same values of
`⟪b i, _ (b j)⟫ - ⟪b j, _ (b i)⟫` for all `i < j`, for a basis `b`, then
`⟪u, S w⟫ - ⟪w, S u⟫ = ⟪u, T w⟫ - ⟪w, T u⟫` for all vectors `u` and `w`: the skew-adjoint parts
of `S` and `T` are equal. -/
theorem inner_sub_inner_eq_of_forall_lt {ι V : Type*} [LinearOrder ι]
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (b : Basis ι ℝ V) {S T : V →ₗ[ℝ] V}
    (h : ∀ i j, i < j →
      ⟪b i, S (b j)⟫_ℝ - ⟪b j, S (b i)⟫_ℝ = ⟪b i, T (b j)⟫_ℝ - ⟪b j, T (b i)⟫_ℝ)
    (u w : V) : ⟪u, S w⟫_ℝ - ⟪w, S u⟫_ℝ = ⟪u, T w⟫_ℝ - ⟪w, T u⟫_ℝ := by
  let β (R : V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (innerₗ V).compl₂ R - ((innerₗ V).compl₂ R).flip
  have hβ (R : V →ₗ[ℝ] V) : (β R).IsAlt := fun v ↦ by simp [β]
  exact LinearMap.congr_fun₂ ((hβ S).ext_basis (hβ T) b h) u w

end Module.Basis

namespace ContinuousLinearMap

/-- **An isometric map near the identity is determined by a skew-adjoint part.** Let `A` preserve
the inner product, and let `T` and `T ∘ A` have the same skew-adjoint part. If `T` and `A` are close
to the identity, in the sense that `‖T - 1‖ + ‖A - 1‖ / 2 < 1`, then `A = 1`. -/
theorem eq_one_of_inner_sub_inner_eq {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {T A : V →L[𝕜] V} (hA : ∀ u w, ⟪A u, A w⟫_𝕜 = ⟪u, w⟫_𝕜)
    (hTA : ‖T - 1‖ + ‖A - 1‖ / 2 < 1)
    (hskew : ∀ u w, ⟪u, T (A w)⟫_𝕜 - ⟪T (A u), w⟫_𝕜 = ⟪u, T w⟫_𝕜 - ⟪T u, w⟫_𝕜) :
    A = 1 := by
  set X := T - 1
  set Y := A - 1 with hY
  have hTv (v : V) : T v = v + X v := by simp [X]
  have hAv (v : V) : A v = v + Y v := by simp [Y]
  -- The two hypotheses combine to `2 ⟪u, Y w⟫ = ⟪X (Y u), w⟫ - ⟪u, X (Y w)⟫ - ⟪Y u, Y w⟫`.
  have key (u w : V) :
      2 * ⟪u, Y w⟫_𝕜 = ⟪X (Y u), w⟫_𝕜 - ⟪u, X (Y w)⟫_𝕜 - ⟪Y u, Y w⟫_𝕜 := by
    have h1 := hskew u w
    have h2 := hA u w
    have hTA (v : V) : T (A v) = T v + Y v + X (Y v) := by
      rw [hAv, map_add, hTv (Y v)]
      abel
    rw [hTA, hTA] at h1
    rw [hAv, hAv] at h2
    simp only [inner_add_left, inner_add_right] at h1 h2
    linear_combination h1 + h2
  -- Taking `u = Y w` gives `2 ‖Y w‖ ^ 2 ≤ (2 ‖X‖ + ‖Y‖) ‖Y‖ ‖w‖ ‖Y w‖`.
  have hbound : ‖Y‖ ≤ (‖X‖ + ‖Y‖ / 2) * ‖Y‖ := by
    refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hXY (v : V) : ‖X (Y v)‖ ≤ ‖X‖ * (‖Y‖ * ‖v‖) := X.le_opNorm_of_le (Y.le_opNorm v)
    have hsq : 2 * ‖Y w‖ ^ 2 ≤ ‖X‖ * (‖Y‖ * ‖Y w‖) * ‖w‖ + ‖Y w‖ * (‖X‖ * (‖Y‖ * ‖w‖)) +
        ‖Y‖ * ‖Y w‖ * (‖Y‖ * ‖w‖) := by
      calc 2 * ‖Y w‖ ^ 2 = ‖2 * ⟪Y w, Y w⟫_𝕜‖ := by simp [inner_self_eq_norm_sq_to_K]
        _ ≤ ‖X (Y (Y w))‖ * ‖w‖ + ‖Y w‖ * ‖X (Y w)‖ + ‖Y (Y w)‖ * ‖Y w‖ := by
          rw [key]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
            (norm_inner_le_norm _ _))
        _ ≤ _ := by gcongr <;> first | exact hXY _ | exact Y.le_opNorm _
    rcases (norm_nonneg (Y w)).eq_or_lt with h | h
    · rw [← h]
      positivity
    · refine le_of_mul_le_mul_right ?_ h
      linarith
  have hy0 : ‖Y‖ = 0 := by nlinarith [norm_nonneg Y]
  rwa [norm_eq_zero, hY, sub_eq_zero] at hy0

end ContinuousLinearMap
