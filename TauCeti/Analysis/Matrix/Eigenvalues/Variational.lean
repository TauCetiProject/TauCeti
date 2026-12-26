/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ky Fan's principles for Hermitian matrices

For a Hermitian matrix `A` indexed by a finite type `ι`, with decreasingly sorted eigenvalues
`λ₀ ≥ ⋯ ≥ λₙ₋₁` (`Matrix.IsHermitian.eigenvalues₀`, `n = card ι`), and `k ≤ n`:

* the largest value of `∑ₐ re (uₐ* A uₐ)` over orthonormal families `u₀, …, uₖ₋₁` of coordinate
  vectors is the sum `λ₀ + ⋯ + λₖ₋₁` of the `k` largest eigenvalues;
* the least value is the sum `λₙ₋₁ + ⋯ + λₙ₋ₖ` of the `k` smallest eigenvalues.

Orthonormality is stated on coordinates, `uₐ* u_b = δₐ_b`. For `k = 1` these are the Rayleigh
characterizations of the extreme eigenvalues; for real symmetric matrices the objective is the
trace `tr (Uᵀ A U)` of the compression of `A` to the columns of `U = (u₀ ⋯ uₖ₋₁)`, which is how
spectral embeddings such as Laplacian eigenmaps are set up.

These are the operator statements `LinearMap.IsSymmetric.isGreatest_sum_re_inner_apply_self` and
`LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self` for the Euclidean operator
`Matrix.toEuclideanLin A`, whose sorted eigenvalues are by definition those of `A`.

A consequence of the maximum principle is Ky Fan's inequality: the sum of the `k` largest
eigenvalues is subadditive, `∑_{i < k} λᵢ(A + B) ≤ ∑_{i < k} λᵢ(A) + ∑_{i < k} λᵢ(B)`; this is the
operator statement `LinearMap.IsSymmetric.prefixSum_eigenvalues_add_le`.

## Main results

* `Matrix.IsHermitian.isGreatest_sum_re_star_dotProduct_mulVec`: Ky Fan's maximum principle.
* `Matrix.IsHermitian.isGreatest_re_star_dotProduct_mulVec`: the case `k = 1`, for the largest
  eigenvalue `⨆ i, hA.eigenvalues i`.
* `Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`: Ky Fan's minimum principle.
* `Matrix.IsHermitian.isLeast_re_star_dotProduct_mulVec`: the case `k = 1`, for the smallest
  eigenvalue `⨅ i, hA.eigenvalues i`.
* `Matrix.IsHermitian.prefixSum_eigenvalues₀_add_le`: Ky Fan's inequality
  `∑_{i < k} λᵢ(A + B) ≤ ∑_{i < k} λᵢ(A) + ∑_{i < k} λᵢ(B)`.

## References

* K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*, Proc. Natl.
  Acad. Sci. USA **35** (1949), 652–655.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Corollary 4.3.39.
-/

public section

open Finset
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- Orthonormal families of the Euclidean space, read on coordinates, are the families of
coordinate vectors with `uₐ* u_b = δₐ_b` (`EuclideanSpace.orthonormal_toLp_iff_star_dotProduct`);
on them the Euclidean quadratic form of `A` is `re (uₐ* A uₐ)`. So the values of
`∑ₐ re (uₐ* A uₐ)` over coordinate families with `uₐ* u_b = δₐ_b` are those of
`∑ₐ re ⟪A wₐ, wₐ⟫` over orthonormal families `(wₐ)`. -/
private theorem setOf_sum_re_star_dotProduct_mulVec_eq (A : Matrix ι ι 𝕜) (k : ℕ) :
    {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))} =
      {s | ∃ w : Fin k → EuclideanSpace 𝕜 ι, Orthonormal 𝕜 w ∧
        ∑ a, RCLike.re ⟪toEuclideanLin A (w a), w a⟫_𝕜 = s} := by
  ext t
  simp_rw [Set.mem_ofPred_eq, re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun a ↦ WithLp.toLp 2 (u a),
      EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.2 hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun a ↦ (w a).ofLp, EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.1
      (by simpa only [WithLp.toLp_ofLp] using hw), rfl⟩

omit [DecidableEq ι] in
/-- The values of `re (v* A v)` over vectors with `v* v = 1` are those of `∑ₐ re (uₐ* A uₐ)` over
families `u : Fin 1 → ι → 𝕜` with `uₐ* u_b = δₐ_b`. -/
private theorem setOf_re_star_dotProduct_mulVec_eq (A : Matrix ι ι 𝕜) :
    {t | ∃ v : ι → 𝕜, star v ⬝ᵥ v = 1 ∧ t = RCLike.re (star v ⬝ᵥ A *ᵥ v)} =
      {t | ∃ u : Fin 1 → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))} := by
  ext t
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one, ite_true]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun _ ↦ v, hv⟩
  · rintro ⟨u, hu⟩
    exact ⟨u 0, hu⟩

/-- **Ky Fan's maximum principle for Hermitian matrices.** For `k ≤ card ι`, the sum
`λ₀ + ⋯ + λₖ₋₁` of the `k` largest eigenvalues of `A` is the largest value of
`∑ₐ re (uₐ* A uₐ)` over families `u₀, …, uₖ₋₁` with `uₐ* u_b = δₐ_b`. -/
theorem IsHermitian.isGreatest_sum_re_star_dotProduct_mulVec (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsGreatest {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))}
      (∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j)) := by
  rw [setOf_sum_re_star_dotProduct_mulVec_eq, ← TauCeti.prefixSum_eq_sum_castLE hk,
    TauCeti.prefixSum_def, hA.eigenvalues₀_eq_eigenvalues]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).isGreatest_sum_re_inner_apply_self
    finrank_euclideanSpace hk

/-- **The Rayleigh principle for the largest eigenvalue.** The largest eigenvalue of a Hermitian
matrix `A` is the largest value of `re (v* A v)` over vectors `v` with `v* v = 1`. -/
theorem IsHermitian.isGreatest_re_star_dotProduct_mulVec [Nonempty ι] (hA : A.IsHermitian) :
    IsGreatest {t | ∃ v : ι → 𝕜, star v ⬝ᵥ v = 1 ∧ t = RCLike.re (star v ⬝ᵥ A *ᵥ v)}
      (⨆ i, hA.eigenvalues i) := by
  have h0 : Fin.castLE Fintype.card_pos (0 : Fin 1) =
      (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) := Fin.ext rfl
  have h := hA.isGreatest_sum_re_star_dotProduct_mulVec (k := 1) Fintype.card_pos
  rwa [← setOf_re_star_dotProduct_mulVec_eq, Fin.sum_univ_one, h0,
    ← hA.iSup_eigenvalues_eq_eigenvalues₀] at h

/-- **Ky Fan's minimum principle for Hermitian matrices.** For `k ≤ card ι`, the sum
`λₙ₋₁ + ⋯ + λₙ₋ₖ` of the `k` smallest eigenvalues of `A` is the least value of
`∑ₐ re (uₐ* A uₐ)` over families `u₀, …, uₖ₋₁` with `uₐ* u_b = δₐ_b`. -/
theorem IsHermitian.isLeast_sum_re_star_dotProduct_mulVec (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    IsLeast {t | ∃ u : Fin k → ι → 𝕜, (∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) ∧
        t = ∑ a, RCLike.re (star (u a) ⬝ᵥ (A *ᵥ u a))}
      (∑ j : Fin k, hA.eigenvalues₀ (Fin.rev (Fin.castLE hk j))) := by
  rw [setOf_sum_re_star_dotProduct_mulVec_eq,
    ← TauCeti.prefixSum_eq_sum_castLE hk (fun j ↦ hA.eigenvalues₀ j.rev),
    TauCeti.prefixSum_def, hA.eigenvalues₀_eq_eigenvalues]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).isLeast_sum_re_inner_apply_self
    finrank_euclideanSpace hk

/-- **The Rayleigh principle for the smallest eigenvalue.** The smallest eigenvalue of a Hermitian
matrix `A` is the least value of `re (v* A v)` over vectors `v` with `v* v = 1`. -/
theorem IsHermitian.isLeast_re_star_dotProduct_mulVec [Nonempty ι] (hA : A.IsHermitian) :
    IsLeast {t | ∃ v : ι → 𝕜, star v ⬝ᵥ v = 1 ∧ t = RCLike.re (star v ⬝ᵥ A *ᵥ v)}
      (⨅ i, hA.eigenvalues i) := by
  have h0 : Fin.rev (Fin.castLE Fintype.card_pos (0 : Fin 1)) =
      (⟨Fintype.card ι - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩ : Fin (Fintype.card ι)) :=
    Fin.ext (by simp [Fin.val_rev])
  have h := hA.isLeast_sum_re_star_dotProduct_mulVec (k := 1) Fintype.card_pos
  rwa [← setOf_re_star_dotProduct_mulVec_eq, Fin.sum_univ_one, h0,
    ← hA.iInf_eigenvalues_eq_eigenvalues₀] at h

/-- **Ky Fan's inequality for Hermitian matrices.** The sum of the `k` largest eigenvalues of
`A + B` is at most the sum of the `k` largest eigenvalues of `A` plus that of `B`. -/
theorem IsHermitian.prefixSum_eigenvalues₀_add_le {B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : ℕ) :
    TauCeti.prefixSum k (hA.add hB).eigenvalues₀ ≤
      TauCeti.prefixSum k hA.eigenvalues₀ + TauCeti.prefixSum k hB.eigenvalues₀ := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hA).prefixSum_eigenvalues_add_le
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace k
  rwa [LinearMap.IsSymmetric.eigenvalues_congr (S₁ := toEuclideanLin A + toEuclideanLin B)
    (map_add _ _ _).symm _ (isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))] at h

end Matrix
