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

For the orthogonal projection `Pₖ` onto the span of `v₀, …, v_{k-1}`, the map `A ∘ Pₖ` is the
truncated singular value expansion `∑_{i < k} σᵢ uᵢ ⊗ vᵢ` of `A`. It has rank at most `k`, and its
error `A - A ∘ Pₖ` sends `vᵢ` to `A vᵢ` for `i ≥ k` and to `0` for `i < k`, so the singular values
of the error are the tail `σ_k, σ_{k+1}, …` of those of `A`.

## Main results

* `LinearMap.norm_apply_sq_eq_sum_singularValues`: `‖A x‖² = ∑ᵢ σᵢ² ‖⟪vᵢ, x⟫‖²`.
* `LinearMap.mul_norm_starProjection_spanIndices_le_norm_apply` and
  `LinearMap.norm_apply_le_of_mem_spanIndices_rightSingularBasis`: the two bounds.
* `LinearMap.norm_starProjection_spanIndices_comp_le`: if `‖A x‖ ≤ a ‖A' x‖` for all `x`, then a
  span of right singular vectors of `A` with large singular values and one of `A'` with small
  singular values are almost orthogonal.
* `LinearMap.singularValues_sub_comp_rightSingularBasis_starProjection`: the singular values of
  `A - A ∘ Pₖ` are `σ_k(A), σ_{k+1}(A), …`.
* `LinearMap.finrank_range_comp_rightSingularBasis_starProjection_le`: `A ∘ Pₖ` has rank at most
  `k`.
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
  rw [← A.norm_operatorAbs_apply, A.operatorAbs.sq_norm_apply_eq_sum_of_eigenbasis
    A.rightSingularBasis A.operatorAbs_rightSingularBasis]
  simp [mul_pow, OrthonormalBasis.repr_apply_apply]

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

/-- The error of the truncated singular value expansion on the right singular basis: `T - T ∘ Pₖ`
sends `vᵢ` to `T vᵢ` for `i ≥ k` and to `0` for `i < k`. -/
private theorem sub_comp_rightSingularBasis_starProjection_apply_rightSingularBasis (T : E →ₗ[𝕜] F)
    (k : ℕ) (j : Fin (finrank 𝕜 E)) :
    (T - T ∘ₗ (T.rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection.toLinearMap)
        (T.rightSingularBasis j) =
      if k ≤ (j : ℕ) then T (T.rightSingularBasis j) else 0 := by
  rw [LinearMap.sub_apply, comp_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.starProjection_spanIndices_apply_self]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> first | omega | simp

/-- The Gram operator of the error `T - T ∘ Pₖ` on the right singular basis: it has `vᵢ` as an
eigenvector, with eigenvalue `σᵢ²` for `i ≥ k` and `0` for `i < k`. -/
private theorem adjoint_comp_sub_comp_rightSingularBasis_starProjection_apply (T : E →ₗ[𝕜] F)
    (k : ℕ) (j : Fin (finrank 𝕜 E)) :
    (adjoint (T -
          T ∘ₗ (T.rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection.toLinearMap) ∘ₗ
        (T - T ∘ₗ (T.rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection.toLinearMap))
        (T.rightSingularBasis j) =
      if k ≤ (j : ℕ) then ((T.singularValues j ^ 2 : ℝ) : 𝕜) • T.rightSingularBasis j else 0 := by
  set P := (T.rightSingularBasis.spanIndices {i | (i : ℕ) < k}).starProjection
  have hP : adjoint (P : E →ₗ[𝕜] E) = P :=
    (Submodule.starProjection_isSymmetric _).adjoint_eq
  rw [comp_apply, sub_comp_rightSingularBasis_starProjection_apply_rightSingularBasis]
  split_ifs with hj
  · have hTT := T.adjoint_comp_self_rightSingularBasis j
    rw [comp_apply] at hTT
    rw [map_sub, adjoint_comp, hP, LinearMap.sub_apply, comp_apply, hTT, map_smul,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.starProjection_spanIndices_apply_self]
    simp only [Set.mem_ofPred_eq]
    rw [ite_eq_right (by omega), smul_zero, sub_zero]
  · exact map_zero _

/-- **The singular values of the truncation error.** For the orthogonal projection `Pₖ` onto the
span of the first `k` right singular vectors of `T`, the singular values of `T - T ∘ Pₖ` are the
tail of those of `T`: `σᵢ(T - T ∘ Pₖ) = σ_{k+i}(T)`. -/
@[simp]
theorem singularValues_sub_comp_rightSingularBasis_starProjection (T : E →ₗ[𝕜] F) (k i : ℕ) :
    (T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap
      ).singularValues i = T.singularValues (k + i) := by
  set C := T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap
  set d := finrank 𝕜 E
  set v := T.rightSingularBasis
  -- Beyond the dimension of `E` both sides vanish.
  rcases le_or_gt d i with hi | hi
  · rw [C.singularValues_of_finrank_le hi, T.singularValues_of_finrank_le (by omega)]
  rcases le_or_gt d k with hk | hk
  · -- If `k ≥ dim E`, the projection is the identity and the error vanishes.
    have hC : C = 0 := v.toBasis.ext fun j ↦ by
      rw [OrthonormalBasis.coe_toBasis,
        sub_comp_rightSingularBasis_starProjection_apply_rightSingularBasis,
        ite_eq_right (by omega), LinearMap.zero_apply]
    rw [hC, singularValues_zero, _root_.zero_apply,
      T.singularValues_of_finrank_le (by omega)]
  -- Otherwise, rotate the basis so that `v_k, …, v_{d-1}` come first and `v₀, …, v_{k-1}` last;
  -- it is then a Gram eigenbasis of `C` with the nonincreasing eigenvalues `σ_{k+j}²`.
  let rot : Fin d ≃ Fin d := (finCycle ⟨k, hk⟩).symm
  have hμ : Antitone fun j : Fin d ↦ T.singularValues (k + j) ^ 2 :=
    fun _ _ hab ↦ T.sq_singularValues_antitone (by simpa using hab)
  have he (j : Fin d) : (adjoint C ∘ₗ C) (v.reindex rot j) =
      ((T.singularValues (k + j) ^ 2 : ℝ) : 𝕜) • v.reindex rot j := by
    rw [OrthonormalBasis.reindex_apply,
      adjoint_comp_sub_comp_rightSingularBasis_starProjection_apply]
    simp only [rot, Equiv.symm_symm, finCycle_apply, Fin.val_add_eq_ite]
    have hj : (j : ℕ) < finrank 𝕜 E := j.isLt
    -- The rotated index `j` sits at position `j + k` of `v`, or `j + k - d` after wrapping around.
    split_ifs with h₁ h₂ h₂
    · omega
    · rw [T.singularValues_of_finrank_le (by omega), sq, mul_zero, RCLike.ofReal_zero, zero_smul]
    · rw [add_comm k]
    · omega
  have h := C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (v.reindex rot) hμ he ⟨i, hi⟩
  exact (sq_eq_sq₀ (C.singularValues_nonneg i) (T.singularValues_nonneg _)).mp h

/-- The truncated singular value expansion `T ∘ Pₖ` has rank at most `k`. -/
theorem finrank_range_comp_rightSingularBasis_starProjection_le (T : E →ₗ[𝕜] F) (k : ℕ) :
    finrank 𝕜 (range
      (T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap)) ≤
        k := by
  have h := T.rightSingularBasis.rank_spanIndices_val_lt_le k
  rw [Finset.coe_filter_univ] at h
  exact (Submodule.finrank_range_comp_starProjection_le _ T).trans (finrank_le_of_rank_le h)

end LinearMap
