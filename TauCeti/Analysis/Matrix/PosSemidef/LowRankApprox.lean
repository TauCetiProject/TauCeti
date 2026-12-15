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

* `Matrix.IsHermitian.posSemidefTruncation`: the spectral truncation, which keeps the positive
  parts of the `k` largest eigenvalues of `B` and replaces the others by `0`.
* `Matrix.IsHermitian.posSemidef_posSemidefTruncation`,
  `Matrix.IsHermitian.rank_posSemidefTruncation_le` and
  `Matrix.IsHermitian.frobenius_norm_sub_posSemidefTruncation_sq`: the spectral truncation is
  positive semidefinite, has rank at most `k` and attains the stated error.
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
    · rw [min_eq_right h, zero_pow two_ne_zero]
      exact sq_nonneg _
  · rw [hC.eigenvalues₀_eq_zero_of_rank_le hrank j (not_lt.1 hj), sub_zero]

/-- The spectral truncation of a Hermitian matrix `B`: keep the positive parts of the first `k`
sorted eigenvalues of `B` in its chosen eigenbasis and set the remaining eigenvalues to zero. The
position of an eigenvalue in the sorted list is read off through the equivalence between
`Fin (Fintype.card n)` and `n` that relates `Matrix.IsHermitian.eigenvalues₀` to
`Matrix.IsHermitian.eigenvalues`. -/
noncomputable def IsHermitian.posSemidefTruncation {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (k : ℕ) : Matrix n n 𝕜 :=
  Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary (diagonal fun i ↦
    ((if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < k then
      max (hB.eigenvalues i) 0 else 0 : ℝ) : 𝕜))

/-- The defining formula of the spectral truncation, with the conjugation by the eigenvector
unitary `U` of `B` written as a matrix product `U D Uᴴ`. -/
theorem IsHermitian.posSemidefTruncation_def {B : Matrix n n 𝕜} (hB : B.IsHermitian) (k : ℕ) :
    hB.posSemidefTruncation k =
      (hB.eigenvectorUnitary : Matrix n n 𝕜) *
        (diagonal fun i ↦
          ((if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < k then
            max (hB.eigenvalues i) 0 else 0 : ℝ) : 𝕜)) *
        (hB.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [posSemidefTruncation, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- The spectral truncation is positive semidefinite. -/
theorem IsHermitian.posSemidef_posSemidefTruncation {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (k : ℕ) : (hB.posSemidefTruncation k).PosSemidef := by
  rw [posSemidefTruncation_def]
  refine (posSemidef_diagonal_iff.2 fun i ↦ RCLike.ofReal_nonneg.2 ?_).mul_mul_conjTranspose_same _
  split_ifs
  exacts [le_max_right _ _, le_rfl]

/-- The spectral truncation at `k` has rank at most `k`. -/
theorem IsHermitian.rank_posSemidefTruncation_le {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (k : ℕ) : (hB.posSemidefTruncation k).rank ≤ k := by
  classical
  rw [posSemidefTruncation_def]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card n)) (β := n) (Fintype.card_fin _)
  refine (Finset.card_le_card_of_injOn (fun i ↦ (e.symm i : ℕ)) (fun i hi ↦ ?_)
    (Fin.val_injective.comp e.symm.injective).injOn).trans_eq (Nat.card_Iio k)
  refine Finset.mem_coe.2 (Finset.mem_Iio.2 (not_le.1 fun h ↦ (Finset.mem_filter.1 hi).2 ?_))
  simp [h.not_gt]

/-- The squared Frobenius distance from `B` to its spectral truncation at `k` is
`∑_{j < k} min(λⱼ, 0)² + ∑_{j ≥ k} λⱼ²`, the least value over the positive semidefinite matrices
of rank at most `k` (`Matrix.IsHermitian.isLeast_posSemidef_rank_le`). -/
theorem IsHermitian.frobenius_norm_sub_posSemidefTruncation_sq {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (k : ℕ) :
    ‖B - hB.posSemidefTruncation k‖ ^ 2 =
      ∑ j : Fin (Fintype.card n),
        if (j : ℕ) < k then min (hB.eigenvalues₀ j) 0 ^ 2 else hB.eigenvalues₀ j ^ 2 := by
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card n)) (β := n) (Fintype.card_fin _) with he
  set d : n → ℝ := fun i ↦ if (e.symm i : ℕ) < k then max (hB.eigenvalues i) 0 else 0 with hd
  -- `B` and its truncation are diagonal in the same eigenbasis.
  have hdiff : B - hB.posSemidefTruncation k =
      Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary
        (diagonal fun i ↦ ((hB.eigenvalues i - d i : ℝ) : 𝕜)) := by
    calc B - hB.posSemidefTruncation k
        = Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary
              (diagonal (RCLike.ofReal ∘ hB.eigenvalues)) -
            Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary (diagonal fun i ↦ (d i : 𝕜)) :=
          congrArg₂ _ hB.spectral_theorem (by rw [posSemidefTruncation])
      _ = _ := by
        rw [← map_sub, diagonal_sub]
        simp only [Function.comp_apply, RCLike.ofReal_sub]
  have hnorm : ‖B - hB.posSemidefTruncation k‖ ^ 2 = ∑ i, (hB.eigenvalues i - d i) ^ 2 := by
    rw [hdiff, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      UnitaryGroup.frobenius_norm_conj, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, RCLike.norm_ofReal, sq_abs]
  rw [hnorm, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hd, Equiv.symm_apply_apply, he, hB.eigenvalues_apply_equivOfCardEq]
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
  · exact ⟨_, hB.posSemidef_posSemidefTruncation k, hB.rank_posSemidefTruncation_le k,
      (hB.frobenius_norm_sub_posSemidefTruncation_sq k).symm.trans (hF _)⟩
  · rintro t ⟨C, hC, hrank, rfl⟩
    exact hF C ▸ sum_ite_le_frobenius_norm_sub_sq hB hC hrank

end Matrix
