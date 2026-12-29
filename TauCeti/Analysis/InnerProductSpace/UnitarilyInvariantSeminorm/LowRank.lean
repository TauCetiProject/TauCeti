/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.SingularValues

/-!
# Mirsky's theorem: best low-rank approximation in unitarily invariant seminorms

Let `T : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces, with
singular values `σ₀ ≥ σ₁ ≥ ⋯` (zero-based, zero from the rank on) and right singular basis
`(vᵢ)`, and let `Pₖ` be the orthogonal projection onto the span of `v₀, …, v_{k-1}`. The map
`T ∘ Pₖ` is the truncated singular value expansion `∑_{i < k} σᵢ uᵢ ⊗ vᵢ` of `T`. This file shows
that it is a best approximation of `T` by maps of rank at most `k` in **every** unitarily
invariant seminorm simultaneously (Mirsky):

  `N (T - T ∘ Pₖ) ≤ N (T - S)` whenever `dim (range S) ≤ k`.

The error `T - T ∘ Pₖ` sends `vᵢ` to `T vᵢ` for `i ≥ k` and to `0` for `i < k`, so its singular
values are the tail `σ_k, σ_{k+1}, …` of those of `T`. On the other side, `S` has vanishing
singular values from index `k` on, so Lidskii's inequality for singular values
(`LinearMap.sum_abs_singularValues_sub_le_kyFanSum`) over the indices `k, …, k + r - 1` bounds
`σ_k(T) + ⋯ + σ_{k+r-1}(T)` by the Ky Fan `r`-sum of `T - S`. Hence the Ky Fan sums of
`T - T ∘ Pₖ` are dominated by those of `T - S`, and Fan dominance
(`TauCeti.UnitarilyInvariantSeminorm.map_le_of_kyFanSum_le`) concludes. The spectral norm, the
Frobenius norm, the Schatten norms and the Ky Fan norms are all unitarily invariant, so this one
statement contains the Eckart–Young theorems for each of them.

## Main results

* `LinearMap.singularValues_sub_comp_rightSingularBasis_starProjection`: the singular values of
  `T - T ∘ Pₖ` are `σ_k(T), σ_{k+1}(T), …`.
* `LinearMap.kyFanSum_sub_comp_rightSingularBasis_starProjection_le`: the Ky Fan sums of
  `T - T ∘ Pₖ` are at most those of `T - S` for every `S` of rank at most `k`.
* `LinearMap.finrank_range_comp_rightSingularBasis_starProjection_le`: `T ∘ Pₖ` has rank at most
  `k`.
* `TauCeti.UnitarilyInvariantSeminorm.map_sub_comp_rightSingularBasis_starProjection_le`:
  **Mirsky's theorem**, `N (T - T ∘ Pₖ) ≤ N (T - S)` for every unitarily invariant seminorm `N`.
* `TauCeti.UnitarilyInvariantSeminorm.isLeast_rankApproximation`: the least value of
  `N (T - S)` over the maps `S` of rank at most `k` is attained at `S = T ∘ Pₖ`.

## References

* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59, Theorem 3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.4.9.1.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IV.3.4
  (Lidskii's inequality for singular values) and Theorem IV.2.2 (Fan dominance).
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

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
  let rot : Fin d ≃ Fin d :=
    { toFun := fun j ↦ ⟨if k ≤ (j : ℕ) then j - k else j + d - k, by split_ifs <;> omega⟩
      invFun := fun j ↦ ⟨if (j : ℕ) + k < d then j + k else j + k - d, by split_ifs <;> omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp only; split_ifs <;> omega)
      right_inv := fun j ↦ Fin.ext (by dsimp only; split_ifs <;> omega) }
  have hμ : Antitone fun j : Fin d ↦ T.singularValues (k + j) ^ 2 :=
    fun _ _ hab ↦ T.sq_singularValues_antitone (by simpa using hab)
  have he (j : Fin d) : (adjoint C ∘ₗ C) (v.reindex rot j) =
      ((T.singularValues (k + j) ^ 2 : ℝ) : 𝕜) • v.reindex rot j := by
    rw [OrthonormalBasis.reindex_apply,
      adjoint_comp_sub_comp_rightSingularBasis_starProjection_apply]
    simp only [rot, Equiv.coe_fn_symm_mk]
    -- The rotated index `j` sits at position `j + k` of `v`, or `j + k - d` after wrapping around.
    split_ifs with h₁ h₂ h₂
    · rw [add_comm k]
    · omega
    · omega
    · rw [T.singularValues_of_finrank_le (by omega), sq, mul_zero, RCLike.ofReal_zero, zero_smul]
  have h := C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (v.reindex rot) hμ he ⟨i, hi⟩
  exact (sq_eq_sq₀ (C.singularValues_nonneg i) (T.singularValues_nonneg _)).mp h

/-- **Ky Fan domination of the truncation error.** For the orthogonal projection `Pₖ` onto the
span of the first `k` right singular vectors of `T` and any `S` of rank at most `k`, every Ky Fan
sum of `T - T ∘ Pₖ` is at most the corresponding Ky Fan sum of `T - S`. -/
theorem kyFanSum_sub_comp_rightSingularBasis_starProjection_le (T : E →ₗ[𝕜] F)
    {S : E →ₗ[𝕜] F} {k : ℕ} (hS : finrank 𝕜 (range S) ≤ k) (r : ℕ) :
    (T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap
      ).kyFanSum r ≤ (T - S).kyFanSum r := by
  have h := T.sum_abs_singularValues_sub_le_kyFanSum S (Ico k (k + r))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
  refine le_trans (le_of_eq ?_) h
  rw [kyFanSum_def, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_sub_comp_rightSingularBasis_starProjection,
    S.singularValues_eq_zero_iff_le_finrank_range.2 (by omega), sub_zero,
    abs_of_nonneg (T.singularValues_nonneg _)]

/-- The truncated singular value expansion `T ∘ Pₖ` has rank at most `k`. -/
theorem finrank_range_comp_rightSingularBasis_starProjection_le (T : E →ₗ[𝕜] F) (k : ℕ) :
    finrank 𝕜 (range
      (T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap)) ≤
        k := by
  rw [range_comp]
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [Submodule.range_starProjection]
  have h := T.rightSingularBasis.rank_spanIndices_val_lt_le k
  rw [coe_filter_univ] at h
  exact finrank_le_of_rank_le h

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Mirsky's theorem.** Truncating the singular value expansion of `T` after `k` terms gives a
best approximation of rank at most `k` in every unitarily invariant seminorm: for the orthogonal
projection `Pₖ` onto the span of the first `k` right singular vectors of `T` and any `S` of rank
at most `k`, `N (T - T ∘ Pₖ) ≤ N (T - S)`. -/
theorem map_sub_comp_rightSingularBasis_starProjection_le (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (T : E →ₗ[𝕜] F) {S : E →ₗ[𝕜] F} {k : ℕ} (hS : finrank 𝕜 (LinearMap.range S) ≤ k) :
    N (T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap) ≤
      N (T - S) :=
  N.map_le_of_kyFanSum_le (T.kyFanSum_sub_comp_rightSingularBasis_starProjection_le hS)

/-- **Mirsky's theorem, as a minimum.** For every unitarily invariant seminorm `N`, the least value
of `N (T - S)` over the maps `S` of rank at most `k` is attained at the truncated singular value
expansion `T ∘ Pₖ`, for `Pₖ` the orthogonal projection onto the span of the first `k` right
singular vectors of `T`. -/
theorem isLeast_rankApproximation (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (T : E →ₗ[𝕜] F) (k : ℕ) :
    IsLeast {t | ∃ S : E →ₗ[𝕜] F, finrank 𝕜 (LinearMap.range S) ≤ k ∧ t = N (T - S)}
      (N (T -
        T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap)) :=
  ⟨⟨_, T.finrank_range_comp_rightSingularBasis_starProjection_le k, rfl⟩, by
    rintro _ ⟨S, hS, rfl⟩
    exact N.map_sub_comp_rightSingularBasis_starProjection_le T hS⟩

end TauCeti.UnitarilyInvariantSeminorm
