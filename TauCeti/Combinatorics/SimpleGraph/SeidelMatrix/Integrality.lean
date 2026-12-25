/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.IntegralEigenvalue

/-!
# Rational Seidel eigenvalues of multiplicity at least two are odd integers

Let `S = J - I - 2A` be the Seidel matrix of a finite graph with adjacency matrix `A`, acting on
`K^n` for a field `K` of characteristic zero, and let `θ` be an eigenvalue of `S` that is a
rational number. If the eigenspace of `θ` has dimension at least `2`, then it contains a nonzero
vector whose coordinates sum to `0`. This vector is an eigenvector of `A` with eigenvalue
`(-1 - θ) / 2` (`SimpleGraph.adjMatrix_mulVec_eq_smul_of_seidelMatrix_mulVec_eq_smul`). So
`(-1 - θ) / 2` is a rational eigenvalue of an integer matrix, hence an integer `w`
(`Matrix.mem_range_algebraMap_of_hasEigenvalue_map`), and `θ = -(2w + 1)` is odd.

An eigenvalue whose eigenspace has dimension more than `n / 2` is rational
(`Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`), so on at least two vertices
it is an odd integer. This is the step from multiplicities to integrality in Neumann's theorem on
equiangular lines.

The dimension cannot be lowered to `1`: the Seidel matrix of the complete graph on three vertices
has the eigenvalue `-2`, with the constant vectors as eigenspace.

## Main results

* `SimpleGraph.exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix`: a rational Seidel
  eigenvalue whose eigenspace has dimension at least `2` is an odd integer.
* `SimpleGraph.exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix`: on at
  least two vertices, a Seidel eigenvalue whose eigenspace has dimension more than half the number
  of vertices is an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.4a, p. 158.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512,
  Theorem 3.4.
-/

public section

open Matrix Module

namespace SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharZero K] (G : SimpleGraph V)
  [DecidableRel G.Adj] {θ : K}

/-- Over a field of characteristic zero, a rational number `θ` whose eigenspace for the Seidel
matrix of a finite graph has dimension at least `2` is an odd integer. -/
theorem exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix
    (hθ : θ ∈ (algebraMap ℚ K).range)
    (h : 1 < finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin θ)) :
    ∃ k : ℤ, Odd k ∧ θ = k := by
  obtain ⟨q, hq⟩ := hθ
  set W := End.eigenspace (G.seidelMatrix K).mulVecLin θ
  -- As `W` has dimension at least `2`, it contains a nonzero vector with coordinate sum `0`.
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ LinearMap.ker ((∑ k, LinearMap.proj k) ∘ₗ W.subtype), v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt <| by
      rwa [finrank_self]
  have hsum : ∑ k, (v : V → K) k = 0 := by simpa using hv
  have hSv : G.seidelMatrix K *ᵥ (v : V → K) = θ • (v : V → K) :=
    End.mem_eigenspace_iff.1 v.property
  -- It is an eigenvector of the adjacency matrix, so `(-1 - θ) / 2` is an integer.
  have hAv := adjMatrix_mulVec_eq_smul_of_seidelMatrix_mulVec_eq_smul K hSv hsum
  obtain ⟨w, hw⟩ : (-1 - θ) / 2 ∈ (algebraMap ℤ K).range := by
    refine mem_range_algebraMap_of_hasEigenvalue_map (M := G.adjMatrix ℤ) (F := ℚ) ?_
      ⟨(-1 - q) / 2, by rw [eq_ratCast] at hq ⊢; push_cast; rw [hq]⟩
    rw [adjMatrix_map]
    exact End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 hAv, by simpa using hv0⟩
  refine ⟨-(2 * w + 1), (odd_two_mul_add_one w).neg, ?_⟩
  rw [eq_intCast] at hw
  push_cast
  linear_combination 2 * hw

/-- Over a field of characteristic zero, if the eigenspace of `θ` for the Seidel matrix of a graph
on `n ≥ 2` vertices has dimension more than `n / 2`, then `θ` is an odd integer. On one vertex the
Seidel matrix is `0`, and its eigenvalue `0` has a `1`-dimensional eigenspace. -/
theorem exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix
    (hV : 1 < Fintype.card V)
    (h : Fintype.card V < 2 * finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin θ)) :
    ∃ k : ℤ, Odd k ∧ θ = k := by
  refine G.exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix
    ((G.seidelMatrix ℚ).mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace ?_) (by omega)
  rwa [seidelMatrix_map]

end SimpleGraph
