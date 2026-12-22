/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Kernel

/-!
# Energy minimization for the Laplacian of a graph

Let `G` be a finite simple graph on `n` vertices with Laplacian `L` and Laplacian eigenvalues
`ν₁ ≥ ⋯ ≥ νₙ = 0` (`SimpleGraph.lapEigenvalues`, at the indices `0, …, n - 1`). For
`k + 1 ≤ n`, the least value of the energy `∑ᵢ xᵢᵀ L xᵢ` over orthonormal families
`x₁, …, x_k` orthogonal to the all-ones vector `𝟙` is `ν_{n-1} + ⋯ + ν_{n-k}`, the sum of the `k`
smallest eigenvalues after `νₙ` (at the indices `n - 2, …, n - 1 - k`). This holds for every
graph, connected or not, since `𝟙` always spans part of the kernel of `L`.

The proof applies `Matrix.PosSemidef.isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero` to
`L` and the all-ones kernel vector, using `SimpleGraph.posSemidef_lapMatrix` and
`SimpleGraph.lapMatrix_mulVec_one_eq_zero`.
This matrix lemma rests on Ky Fan's minimum principle orthogonal to a bottom eigenvector.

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
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  simpa only [lapEigenvalues_def, Pi.one_def] using
    (posSemidef_lapMatrix ℝ G).isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero
      (one_ne_zero : (1 : V → ℝ) ≠ 0) (G.lapMatrix_mulVec_one_eq_zero (R := ℝ)) hk

end SimpleGraph
