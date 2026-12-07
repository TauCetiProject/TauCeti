/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.InnerProductSpace.Spectral.KyFan.Kernel
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Energy minimization for the Laplacian of a graph

Let `G` be a finite simple graph on `n` vertices with Laplacian `L` and Laplacian eigenvalues
`ν₁ ≥ ⋯ ≥ νₙ = 0` (`SimpleGraph.lapEigenvalues`, at the indices `0, …, n - 1`). For
`k + 1 ≤ n`, the least value of the energy `∑ᵢ xᵢᵀ L xᵢ` over orthonormal families
`x₁, …, x_k` orthogonal to the all-ones vector `𝟙` is `ν_{n-1} + ⋯ + ν_{n-k}`, the sum of the `k`
smallest eigenvalues after `νₙ` (at the indices `n - 2, …, n - 1 - k`). This holds for every
graph, connected or not, since `𝟙` always spans part of the kernel of `L`.

The proof is Ky Fan's minimum principle orthogonal to a bottom eigenvector
(`LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq`), for the positive
operator of `L` on Euclidean space and the kernel vector `𝟙`, an eigenvector for the eigenvalue
`0 ≤ νₙ`.

## Main results

* `SimpleGraph.isLeast_sum_quadForm_lapMatrix`: the least energy of `k` orthonormal vectors
  orthogonal to `𝟙` is `ν_{n-1} + ⋯ + ν_{n-k}`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, Theorem 3.2.1, p. 32.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, Theorem 13.4.1,
  p. 287.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Energy minimization**: for `k + 1 ≤ n`, the least value of `∑ᵢ xᵢᵀ L xᵢ` over orthonormal
families `x₁, …, x_k` of real vectors orthogonal to the all-ones vector is
`ν_{n-1} + ⋯ + ν_{n-k}`, the Laplacian eigenvalues at the indices `n - 2, …, n - 1 - k`. -/
theorem isLeast_sum_quadForm_lapMatrix {k : ℕ} (hk : k + 1 ≤ Fintype.card V) :
    IsLeast {t | ∃ x : Fin k → V → ℝ, (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧
        (∀ i, x i ⬝ᵥ (fun _ ↦ 1) = 0) ∧ t = ∑ i, x i ⬝ᵥ (G.lapMatrix ℝ *ᵥ x i)}
      (∑ i : Fin k, lapEigenvalues G ⟨Fintype.card V - 2 - i.val, by omega⟩) := by
  have hT : (toEuclideanLin (G.lapMatrix ℝ)).IsPositive :=
    isPositive_toEuclideanLin_iff.2 (posSemidef_lapMatrix ℝ G)
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- the all-ones vector is a nonzero kernel vector of `L`
  set e : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ 1)
  have he : e ≠ 0 := fun h ↦ by
    simpa [e] using congrFun (congrArg WithLp.ofLp h) hne.some
  have hTe : toEuclideanLin (G.lapMatrix ℝ) e = 0 := by
    simp [e, ← Pi.one_def, G.lapMatrix_mulVec_one_eq_zero (R := ℝ)]
  have h := hT.isSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq finrank_euclideanSpace he
    (hT.nonneg_eigenvalues _) (by rw [hTe, RCLike.ofReal_zero, zero_smul]) hk
  rw [lapEigenvalues_def, IsHermitian.eigenvalues₀_eq_eigenvalues]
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

end SimpleGraph
