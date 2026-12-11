/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.KyFan.Kernel
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Minimum energy orthogonal to the constant vector

For a real positive semidefinite matrix annihilating the all-ones vector, the least sum of
quadratic forms over an orthonormal, mean-zero family is the sum of the smallest eigenvalues
after removing one zero eigenvalue. This matrix form of Ky Fan's minimum principle applies
both to graph Laplacians and to reconstruction energies in locally linear embedding.
-/

public section

open Finset
open scoped InnerProductSpace

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- For a positive semidefinite matrix with the constant vector in its kernel, the least
total quadratic form of `k` orthonormal vectors orthogonal to the constant vector is the sum
of its `k` smallest eigenvalues after removing one zero eigenvalue. -/
theorem PosSemidef.isLeast_sum_dotProduct_mulVec_of_mulVec_one_eq_zero (hM : M.PosSemidef)
    (hM1 : M *ᵥ 1 = 0) {k : ℕ} (hk : k + 1 ≤ Fintype.card V) :
    IsLeast {t | ∃ x : Fin k → V → ℝ, (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧
        (∀ i, x i ⬝ᵥ 1 = 0) ∧ t = ∑ i, x i ⬝ᵥ (M *ᵥ x i)}
      (∑ i : Fin k, hM.1.eigenvalues₀ ⟨Fintype.card V - 2 - i.val, by omega⟩) := by
  have hT : M.toEuclideanLin.IsPositive := isPositive_toEuclideanLin_iff.2 hM
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have he : e ≠ 0 := fun h ↦ by
    simpa [e] using congrFun (congrArg WithLp.ofLp h) hne.some
  have hTe : M.toEuclideanLin e = 0 := by
    simp [e, hM1]
  have h := hT.isSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq finrank_euclideanSpace he
    (hT.nonneg_eigenvalues _) (by rw [hTe, RCLike.ofReal_zero, zero_smul]) hk
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues]
  convert h using 2
  ext t
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    refine ⟨fun i ↦ WithLp.toLp 2 (x i), orthonormal_iff_ite.2 fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · simpa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using hx i j
    · simpa [e, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using h1 i
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.re_to_real, inner_toEuclideanLin_toLp_eq_dotProduct_mulVec]
  · rintro ⟨w, hw, h1, rfl⟩
    refine ⟨fun i ↦ WithLp.ofLp (w i), fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        orthonormal_iff_ite.1 hw i j
    · simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h1 i
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [← inner_toEuclideanLin_toLp_eq_dotProduct_mulVec, WithLp.toLp_ofLp, RCLike.re_to_real]

end Matrix
