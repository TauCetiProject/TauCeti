/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Best positive semidefinite approximation of bounded rank

Let `B` be a Hermitian matrix over `ℝ` or `ℂ` with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}`, listed
with multiplicity. Among the positive semidefinite matrices `C` of rank at most `k`, the least
squared Frobenius distance `‖B - C‖_F² = ∑ᵢⱼ |Bᵢⱼ - Cᵢⱼ|²` is

`∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²`,

attained by keeping the positive parts of the `k` largest eigenvalues in the spectral
decomposition of `B` and replacing the others by `0`. This is the optimality of classical
(Torgerson) scaling among `k`-dimensional configurations for the criterion `tr (B - B̂)²`.

The lower bound is the Hoffman–Wielandt inequality
`Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq`: the sorted eigenvalues
`γⱼ` of `C` are nonnegative and vanish from index `k` on, and `min(λ, 0)² ≤ (λ - γ)²` for `γ ≥ 0`.
The bound holds for every `k`; for `k ≥ n` it is the squared distance from `B` to the cone of
positive semidefinite matrices.

## Main results

* `Matrix.IsHermitian.isLeast_posSemidef_rank_le`: the least value of `∑ᵢⱼ ‖Bᵢⱼ - Cᵢⱼ‖²` over the
  positive semidefinite `C` of rank at most `k` is `∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²`.

## References

* K. V. Mardia, J. T. Kent and J. M. Bibby, *Multivariate Analysis*, Academic Press, 1979,
  Theorem 14.4.2, p. 408.
-/

public section

open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The lower bound: a positive semidefinite `C` of rank at most `k` is at squared Frobenius
distance at least `∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²` from `B`. -/
private theorem sum_ite_le_frobenius_norm_sub_sq {B C : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hC : C.PosSemidef) {k : ℕ} (hrank : C.rank ≤ k) :
    (∑ j : Fin (Fintype.card n),
        if (j : ℕ) < k then min (hB.eigenvalues₀ j) 0 ^ 2 else hB.eigenvalues₀ j ^ 2) ≤
      ‖B - C‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (hB.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hC.isHermitian)
  split_ifs with hj
  · -- `min(λ, 0)² ≤ (λ - γ)²` for `γ ≥ 0`.
    have hγ := hC.eigenvalues₀_nonneg j
    rcases le_total (hB.eigenvalues₀ j) 0 with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      exact (zero_pow two_ne_zero).trans_le (sq_nonneg _)
  · rw [hC.eigenvalues₀_eq_zero_of_rank_le hrank j (not_lt.1 hj), sub_zero]

/-- The attainer: the spectral decomposition of `B` with the eigenvalues `λⱼ` replaced by
`max(λⱼ, 0)` for `j < k` and by `0` for `j ≥ k`. -/
private theorem exists_posSemidef_rank_le_frobenius_norm_sub_sq_eq {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (k : ℕ) :
    ∃ C : Matrix n n 𝕜, C.PosSemidef ∧ C.rank ≤ k ∧ ‖B - C‖ ^ 2 =
      ∑ j : Fin (Fintype.card n),
        if (j : ℕ) < k then min (hB.eigenvalues₀ j) 0 ^ 2 else hB.eigenvalues₀ j ^ 2 := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) with he
  set d : Fin (Fintype.card n) → ℝ := fun j ↦ if (j : ℕ) < k then max (hB.eigenvalues₀ j) 0 else 0
  set U := hB.eigenvectorUnitary
  set D : Matrix n n 𝕜 := diagonal fun i ↦ (d (e.symm i) : 𝕜) with hD
  have hd (j) : 0 ≤ d j := by
    simp only [d]
    split_ifs <;> simp
  refine ⟨(U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ, ?_, ?_, ?_⟩
  · exact (posSemidef_diagonal_iff.2 fun i ↦
      RCLike.ofReal_nonneg.2 (hd _)).mul_mul_conjTranspose_same _
  · classical
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal]
    -- The nonzero diagonal entries sit at indices `e j` with `j < k`.
    refine (Fintype.card_le_of_injective (fun i ↦ (⟨e.symm i.val, ?_⟩ : Fin k)) ?_).trans_eq
      (Fintype.card_fin k)
    · by_contra h
      exact i.property (by simp [d, h])
    · intro i i' h
      exact Subtype.ext (e.symm.injective (Fin.ext (Fin.mk.inj_iff.1 h)))
  · have hBU : (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
        (U : Matrix n n 𝕜)ᴴ = B := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using
        hB.spectral_theorem.symm
    have hBC : B - (U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ =
        (U : Matrix n n 𝕜) * (diagonal (RCLike.ofReal ∘ hB.eigenvalues) - D) *
          (U : Matrix n n 𝕜)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hBU]
    rw [hBC, UnitaryGroup.frobenius_norm_conj, hD, diagonal_sub, frobenius_norm_diagonal,
      EuclideanSpace.norm_sq_eq, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply, he, hB.eigenvalues_apply_equivOfCardEq,
      ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs, d]
    split_ifs
    · rcases le_total (hB.eigenvalues₀ j) 0 with h | h <;> simp [h]
    · rw [sub_zero]

/-- **Best positive semidefinite approximation of rank at most `k`** in the Frobenius norm: for a
Hermitian `B` with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯` (`Matrix.IsHermitian.eigenvalues₀`), the least value
of `∑ᵢⱼ ‖Bᵢⱼ - Cᵢⱼ‖²` over the positive semidefinite `C` of rank at most `k` is
`∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²`. -/
theorem IsHermitian.isLeast_posSemidef_rank_le {B : Matrix n n 𝕜} (hB : B.IsHermitian) (k : ℕ) :
    IsLeast {t | ∃ C : Matrix n n 𝕜, C.PosSemidef ∧ C.rank ≤ k ∧
        t = ∑ i, ∑ j, ‖B i j - C i j‖ ^ 2}
      (∑ j : Fin (Fintype.card n),
        if (j : ℕ) < k then min (hB.eigenvalues₀ j) 0 ^ 2 else hB.eigenvalues₀ j ^ 2) := by
  -- The squared Frobenius distance is the sum of the squared entry distances.
  have hF (C : Matrix n n 𝕜) : ‖B - C‖ ^ 2 = ∑ i, ∑ j, ‖B i j - C i j‖ ^ 2 :=
    (frobenius_norm_sq_eq_sum_norm_sq _).trans <| Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.sub_apply]
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hrank, h⟩ := exists_posSemidef_rank_le_frobenius_norm_sub_sq_eq hB k
    exact ⟨C, hC, hrank, h.symm.trans (hF C)⟩
  · rintro t ⟨C, hC, hrank, rfl⟩
    exact hF C ▸ sum_ite_le_frobenius_norm_sub_sq hB hC hrank

end Matrix
