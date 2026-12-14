/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Best positive semidefinite approximation of bounded rank

Let `B` be a Hermitian matrix over `ℝ` or `ℂ` with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}`, listed
with multiplicity. Among the positive semidefinite matrices `C` of rank at most `k`, the least
squared Frobenius distance `‖B - C‖_F² = ∑ᵢⱼ |Bᵢⱼ - Cᵢⱼ|²` is

`∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²`,

attained by keeping the positive parts of the `k` largest eigenvalues in the spectral
decomposition of `B` and replacing the others by `0`.

For a real symmetric dissimilarity matrix, let `B` be the result of double centering the
entrywise squared dissimilarities and multiplying by `-1/2`. Classical (Torgerson) scaling
then minimizes `‖B - B̂‖_F²` over Gram matrices `B̂` of configurations in `ℝ^k`.

The lower bound is the Hoffman–Wielandt inequality
`Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq`: the sorted eigenvalues
`γⱼ` of `C` are nonnegative and vanish from index `k` on, and `min(λ, 0)² ≤ (λ - γ)²` for `γ ≥ 0`.
The bound holds for every `k`; for `k ≥ n` it is the squared distance from `B` to the cone of
positive semidefinite matrices.

## Main results

* `Matrix.IsHermitian.posSemidefTruncation_spec` certifies that the spectral truncation
  is positive semidefinite, has rank at most `k` and attains the stated error.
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
    rw [sq_le_sq]
    simpa only [min_eq_right hγ, sub_zero, abs_zero, max_eq_left (abs_nonneg (_ : ℝ))] using
      abs_min_sub_min_le_max (hB.eigenvalues₀ j) 0 (hC.isHermitian.eigenvalues₀ j) 0
  · rw [hC.eigenvalues₀_eq_zero_of_rank_le hrank j (not_lt.1 hj), sub_zero]

/-- Keep the positive parts of the first `k` sorted eigenvalues of `B` in its chosen
eigenbasis and set the remaining eigenvalues to zero. -/
@[expose] noncomputable def IsHermitian.posSemidefTruncation {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (k : ℕ) : Matrix n n 𝕜 :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let d := fun j : Fin (Fintype.card n) ↦ if (j : ℕ) < k then max (hB.eigenvalues₀ j) 0 else 0
  Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary (diagonal fun i ↦ (d (e.symm i) : 𝕜))

/-- The spectral truncation is feasible and attains the optimal squared Frobenius error. -/
theorem IsHermitian.posSemidefTruncation_spec {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (k : ℕ) :
    (hB.posSemidefTruncation k).PosSemidef ∧ (hB.posSemidefTruncation k).rank ≤ k ∧
      ‖B - hB.posSemidefTruncation k‖ ^ 2 =
        ∑ j : Fin (Fintype.card n),
          if (j : ℕ) < k then min (hB.eigenvalues₀ j) 0 ^ 2 else hB.eigenvalues₀ j ^ 2 := by
  unfold posSemidefTruncation
  dsimp only
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) with he
  set d : Fin (Fintype.card n) → ℝ := fun j ↦ if (j : ℕ) < k then max (hB.eigenvalues₀ j) 0 else 0
  set D : Matrix n n 𝕜 := diagonal fun i ↦ (d (e.symm i) : 𝕜) with hD
  have hd (j) : 0 ≤ d j := by
    simp only [d]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · exact (posSemidef_diagonal_iff.2 fun i ↦
      RCLike.ofReal_nonneg.2 (hd _)).mul_mul_conjTranspose_same _
  · classical
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [hD, rank_diagonal, Fintype.card_subtype]
    refine (Finset.card_le_card_of_injOn (Fin.val ∘ e.symm) ?_
      (Fin.val_injective.comp e.symm.injective).injOn).trans_eq (Nat.card_Iio k)
    intro i hi
    apply Finset.mem_Iio.mpr
    change (e.symm i : ℕ) < k
    by_contra h
    exact (Finset.mem_filter.mp hi).2 (by simp [d, h])
  · conv_lhs =>
      lhs
      arg 1
      lhs
      rw [hB.spectral_theorem]
    rw [← map_sub, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      UnitaryGroup.frobenius_norm_conj]
    rw [hD, diagonal_sub, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.toLp_apply]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, he, hB.eigenvalues_apply_equivOfCardEq,
      ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs, d]
    split_ifs
    · rw [← min_sub_sub_left, sub_self, sub_zero, min_comm]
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
  · obtain ⟨hC, hrank, h⟩ := hB.posSemidefTruncation_spec k
    exact ⟨_, hC, hrank, h.symm.trans (hF _)⟩
  · rintro t ⟨C, hC, hrank, rfl⟩
    exact hF C ▸ sum_ite_le_frobenius_norm_sub_sq hB hC hrank

end Matrix
