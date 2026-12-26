/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.TwoGraph
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Matrix.Charpoly.IntegralEigenvalue

/-!
# Integrality and multiplicities of Seidel eigenvalues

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

When `S` is annihilated by a split quadratic `(S - ρ₁ I)(S - ρ₂ I) = 0` with `ρ₁ ≠ ρ₂`, its
eigenspaces at `ρ₁` and `ρ₂` are complementary, so their dimensions `m₁` and `m₂` satisfy
`m₁ + m₂ = n` and `m₁ ρ₁ + m₂ ρ₂ = 0` (since `tr S = 0`). Because the off-diagonal entries of `S²`
determine `ρ₁ + ρ₂ = n - 2 - 2a` as an integer whenever `n ≥ 2`, where `a` is the number of odd
triples containing any given pair of distinct vertices
(`SimpleGraph.add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`), distinct multiplicities `m₁ ≠ m₂`
force `ρ₁` to be rational, hence an integer, and an odd integer whenever `m₁ ≥ 2`.

## Main results

* `SimpleGraph.exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix`: a rational Seidel
  eigenvalue whose eigenspace has dimension at least `2` is an odd integer.
* `SimpleGraph.exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix`: on at
  least two vertices, a Seidel eigenvalue whose eigenspace has dimension more than half the number
  of vertices is an odd integer.
* `SimpleGraph.finrank_eigenspace_seidelMatrix_add_finrank_eigenspace`: for a Seidel matrix
  annihilated by `(S - ρ₁ I)(S - ρ₂ I)` with `ρ₁ ≠ ρ₂`, the eigenspace dimensions add up to `n`.
* `SimpleGraph.finrank_eigenspace_seidelMatrix_mul_add_eq_zero`: the eigenspace dimensions
  weighted by `ρ₁` and `ρ₂` sum to `0`.
* `SimpleGraph.exists_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`: if `ρ₁` is an
  eigenvalue of such a Seidel matrix and `m₁ ≠ m₂`, then `ρ₁` is an integer.
* `SimpleGraph.exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`: if moreover
  `m₁ ≥ 2`, then `ρ₁` is an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.3 and Theorem 10.6.4a,
  p. 158.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512,
  Theorem 3.4.
-/

public section

open Matrix Module

namespace SimpleGraph

section SingleEigenvalue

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

end SingleEigenvalue

private theorem mulVecLin_sub_smul_one_mul_eq_zero {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] {M : Matrix V V K} {ρ₁ ρ₂ : K}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) :
    (M.mulVecLin - ρ₁ • 1) * (M.mulVecLin - ρ₂ • 1) = 0 := by
  simpa [End.one_eq_id, End.mul_eq_comp] using congr(mulVecLin $h)

section TwoEigenvalues

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] (G : SimpleGraph V)
  [DecidableRel G.Adj] {ρ₁ ρ₂ : K}

/-- If the Seidel matrix `S` of a graph on `n` vertices over a field `K` satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then the dimensions of the `ρ₁`- and
`ρ₂`-eigenspaces add up to `n`. -/
theorem finrank_eigenspace_seidelMatrix_add_finrank_eigenspace
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) +
      finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂) =
      Fintype.card V := by
  rw [End.finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
      (mulVecLin_sub_smul_one_mul_eq_zero h) hρ,
    finrank_fintype_fun_eq_card]

/-- If the Seidel matrix `S` of a graph over a field `K` satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then the eigenspace dimensions weighted by
`ρ₁` and `ρ₂` sum to `0`, since `S` has trace `0`. -/
theorem finrank_eigenspace_seidelMatrix_mul_add_eq_zero
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    (finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) : K) * ρ₁ +
      (finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂) : K) * ρ₂ = 0 := by
  have htr := End.trace_eq_of_sub_smul_one_mul_eq_zero (mulVecLin_sub_smul_one_mul_eq_zero h) hρ
  rw [trace_mulVecLin_eq, G.trace_seidelMatrix K] at htr
  exact htr.symm

/-- If the Seidel matrix `S` of a graph over a field `K` of characteristic zero satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0`, `ρ₁` is an eigenvalue of `S`, and the `ρ₁`- and
`ρ₂`-eigenspaces have different dimensions, then `ρ₁` is an integer. -/
theorem exists_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero [CharZero K]
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0)
    (hρ₁ : End.HasEigenvalue (G.seidelMatrix K).mulVecLin ρ₁)
    (hne : finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) ≠
      finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂)) :
    ∃ k : ℤ, ρ₁ = k := by
  rcases le_or_gt (Fintype.card V) 1 with hn | hn
  · -- On at most one vertex `S = 0`, so every eigenvalue is `0`.
    obtain ⟨v, hv⟩ := hρ₁.exists_hasEigenvector
    have hS0 : G.seidelMatrix K = 0 := by
      ext u w
      have : u = w := Fintype.card_le_one_iff.mp hn u w
      simp [this]
    have hv0 : ρ₁ • v = 0 := by
      simpa [hS0] using hv.apply_eq_smul.symm
    exact ⟨0, by simpa using (smul_eq_zero.mp hv0).resolve_right hv.2⟩
  have hρ : ρ₁ ≠ ρ₂ := fun e ↦ hne (by rw [e])
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn
  set m₁ := finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁)
  set m₂ := finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂)
  set s : ℤ := (Fintype.card V : ℤ) - 2 - 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard
  -- `ρ₁ + ρ₂` is an integer and `m₁ ρ₁ + m₂ ρ₂ = 0`, so `ρ₁` is rational when `m₁ ≠ m₂`.
  have hadd : ρ₁ + ρ₂ = (s : K) := by
    have := G.add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero h huv
    simpa [s] using this
  have htr : (m₁ : K) * ρ₁ + (m₂ : K) * ρ₂ = 0 :=
    G.finrank_eigenspace_seidelMatrix_mul_add_eq_zero h hρ
  have hmne : (m₁ : K) - m₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hrat : ρ₁ ∈ (algebraMap ℚ K).range := by
    refine ⟨-((m₂ : ℚ) * s) / ((m₁ : ℚ) - m₂), ?_⟩
    rw [eq_ratCast]
    push_cast
    rw [div_eq_iff hmne]
    linear_combination (m₂ : K) * hadd - htr
  obtain ⟨k, hk⟩ : ρ₁ ∈ (algebraMap ℤ K).range := by
    refine mem_range_algebraMap_of_hasEigenvalue_map (M := G.seidelMatrix ℤ) (F := ℚ) ?_ hrat
    rwa [seidelMatrix_map]
  exact ⟨k, by simpa [eq_intCast] using hk.symm⟩

/-- If the Seidel matrix `S` of a graph over a field `K` of characteristic zero satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0`, the `ρ₁`-eigenspace has dimension at least `2`, and the
`ρ₁`- and `ρ₂`-eigenspaces have different dimensions, then `ρ₁` is an odd integer. -/
theorem exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero [CharZero K]
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0)
    (hm₁ : 1 < finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁))
    (hne : finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) ≠
      finrank K (End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂)) :
    ∃ k : ℤ, Odd k ∧ ρ₁ = k := by
  have hρ₁ : End.HasEigenvalue (G.seidelMatrix K).mulVecLin ρ₁ :=
    End.hasEigenvalue_iff.mpr fun hbot ↦ by
      rw [hbot, finrank_bot] at hm₁
      omega
  obtain ⟨k, hk⟩ := G.exists_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero h hρ₁ hne
  exact G.exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix
    ⟨k, by simpa using hk.symm⟩ hm₁

end TwoEigenvalues

end SimpleGraph
