/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ky Fan's minimum principle for Hermitian matrices

For a Hermitian matrix `A` of size `n` and `k ≤ n`, the least value of `∑ᵢ xᵢᴴ A xᵢ` over
orthonormal families of `k` coordinate vectors is the sum of the `k` smallest eigenvalues of `A`.
This is the coordinate form of `LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self`.

## Main results

* `Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`: Ky Fan's minimum principle.

## References

* K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*,
  Proc. Nat. Acad. Sci. U.S.A. 35 (1949), 652–655.
-/

public section

open Finset

namespace Matrix

variable {𝕜 V : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V] {A : Matrix V V 𝕜}

/-- **Ky Fan's minimum principle.** The least value of `∑ᵢ xᵢᴴ A xᵢ` over orthonormal families of
`k ≤ n` vectors is the sum of the `k` smallest eigenvalues of the Hermitian matrix `A`, which have
the indices `n - 1, …, n - k` in the decreasing enumeration. -/
theorem IsHermitian.isLeast_sum_re_star_dotProduct_mulVec (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    IsLeast {t | ∃ x : Fin k → V → 𝕜, (∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0) ∧
        t = ∑ i, RCLike.re (star (x i) ⬝ᵥ (A *ᵥ x i))}
      (∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j).rev) := by
  have horth (x : Fin k → EuclideanSpace 𝕜 V) : Orthonormal 𝕜 x ↔
      ∀ i j, star (x i).ofLp ⬝ᵥ (x j).ofLp = if i = j then 1 else 0 := by
    simp only [orthonormal_iff_ite, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h := (isSymmetric_toEuclideanLin_iff.2 hA).isLeast_sum_re_inner_apply_self
    finrank_euclideanSpace hk
  rw [← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk] at h
  rw [hA.eigenvalues₀_eq_eigenvalues]
  convert h using 1
  ext t
  simp only [Set.mem_ofPred_eq, horth, re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ WithLp.toLp 2 (x i), hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ (x i).ofLp, hx, rfl⟩

end Matrix
