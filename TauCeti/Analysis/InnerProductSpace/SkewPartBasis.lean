/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The skew-adjoint part of an endomorphism is determined by its upper triangular entries

For an endomorphism `S` of a real inner product space, the bilinear form
`(u, w) ↦ ⟪u, S w⟫ - ⟪w, S u⟫` is alternating, so it is determined by its values on pairs
`(b i, b j)` with `i < j` of vectors of any basis `b` indexed by a linearly ordered type
(`Module.Basis.inner_sub_inner_eq_of_forall_lt`). These are the strictly upper triangular entries
of the matrix of twice the skew-adjoint part of `S`, when `b` is orthonormal.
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
  -- Both sides are bilinear in `(u, w)`; compare them on pairs of basis vectors.
  let β (R : V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u w ↦ ⟪u, R w⟫_ℝ - ⟪w, R u⟫_ℝ)
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left, inner_add_right]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring)
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left, inner_add_right]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring)
  have hβ : β S = β T := by
    refine LinearMap.ext_basis b b fun i j ↦ ?_
    simp only [LinearMap.mk₂_apply, β]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h i j hij
    · simp
    · linarith [h j i hij]
  exact congrArg (fun B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ B u w) hβ

end Module.Basis
