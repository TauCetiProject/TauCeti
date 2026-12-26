/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections onto spans of right singular vectors

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces with right
singular basis `(vᵢ)` and singular values `(σᵢ)`. For a set `s` of indices, the span of the `vᵢ`
with `i ∈ s` is `A.rightSingularBasis.spanIndices s`. This file bounds `‖A x‖` from below by the
component of `x` in such a span, and from above on it, and compares the spans of two maps.

## Main results

* `LinearMap.norm_apply_sq_eq_sum_singularValues`: `‖A x‖² = ∑ᵢ σᵢ² ‖⟪vᵢ, x⟫‖²`.
* `LinearMap.mul_norm_starProjection_spanIndices_le_norm_apply` and
  `LinearMap.norm_apply_le_of_mem_spanIndices_rightSingularBasis`: the two bounds.
* `LinearMap.norm_starProjection_spanIndices_comp_le`: if `‖A x‖ ≤ a ‖A' x‖` for all `x`, then a
  span of right singular vectors of `A` with large singular values and one of `A'` with small
  singular values are almost orthogonal.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- In the right singular basis, `‖A x‖² = ∑ᵢ σᵢ² ‖⟪vᵢ, x⟫‖²`. -/
theorem norm_apply_sq_eq_sum_singularValues (A : E →ₗ[𝕜] F) (x : E) :
    ‖A x‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E),
      (A.singularValues i * ‖⟪A.rightSingularBasis i, x⟫_𝕜‖) ^ 2 := by
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
  conv_lhs =>
    enter [2]
    rw [← A.rightSingularBasis.sum_repr' x]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, inner_apply_rightSingularBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, RCLike.conj_mul]
  push_cast
  ring

/-- If `c ≤ σᵢ(A)` for the indices in `s`, then `A` stretches every vector by at least `c` times
its component along the right singular vectors with index in `s`: `c ‖P_s x‖ ≤ ‖A x‖`. -/
theorem mul_norm_starProjection_spanIndices_le_norm_apply (A : E →ₗ[𝕜] F)
    {s : Set (Fin (finrank 𝕜 E))} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i ∈ s, c ≤ A.singularValues i)
    (x : E) : c * ‖(A.rightSingularBasis.spanIndices s).starProjection x‖ ≤ ‖A x‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, A.rightSingularBasis.norm_starProjection_spanIndices_sq,
    A.norm_apply_sq_eq_sum_singularValues, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  rw [← mul_pow]
  gcongr
  exact hs i (Finset.mem_filter.1 hi).2

/-- If `σᵢ(A) ≤ c` for the indices in `s`, then `‖A x‖ ≤ c ‖x‖` on the span of the right singular
vectors with index in `s`. -/
theorem norm_apply_le_of_mem_spanIndices_rightSingularBasis (A : E →ₗ[𝕜] F)
    {s : Set (Fin (finrank 𝕜 E))} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i ∈ s, A.singularValues i ≤ c)
    {x : E} (hx : x ∈ A.rightSingularBasis.spanIndices s) : ‖A x‖ ≤ c * ‖x‖ :=
  A.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis A.rightSingularBasis
    A.adjoint_comp_self_rightSingularBasis hc
    (fun i hi ↦ pow_le_pow_left₀ (A.singularValues_nonneg _) (hs i hi) 2) hx

/-- **Comparison of singular subspaces.** Let `‖A x‖ ≤ a ‖A' x‖` for all `x`. The span of right
singular vectors of `A` with singular values at least `c` and the span of right singular vectors of
`A'` with singular values at most `b` are almost orthogonal: the product of the two projections has
norm at most `a b / c`. -/
theorem norm_starProjection_spanIndices_comp_le {A A' : E →ₗ[𝕜] F}
    {s s' : Set (Fin (finrank 𝕜 E))} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ x, ‖A x‖ ≤ a * ‖A' x‖) (hs : ∀ i ∈ s, c ≤ A.singularValues i)
    (hs' : ∀ i ∈ s', A'.singularValues i ≤ b) :
    ‖(A.rightSingularBasis.spanIndices s).starProjection ∘L
      (A'.rightSingularBasis.spanIndices s').starProjection‖ ≤ a * b / c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y := (A'.rightSingularBasis.spanIndices s').starProjection x
  have hy : ‖y‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x
  have h1 := A.mul_norm_starProjection_spanIndices_le_norm_apply hc.le hs y
  have h2 := A'.norm_apply_le_of_mem_spanIndices_rightSingularBasis hb hs'
    (Submodule.starProjection_apply_mem _ x)
  rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  calc _ ≤ a * ‖A' y‖ := h1.trans (h y)
    _ ≤ a * (b * ‖y‖) := by gcongr
    _ ≤ a * b * ‖x‖ := by rw [← mul_assoc]; gcongr

end LinearMap
