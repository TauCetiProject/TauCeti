/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Seidel eigenvalues of large multiplicity are odd integers

Let `S` be the Seidel matrix of a graph on `n ≥ 2` vertices and `θ` a real eigenvalue of `S`
whose eigenspace has dimension greater than `n / 2`. Then `θ` is an odd integer.

The dimension of the eigenspace is at most the multiplicity of `θ` as a root of the
characteristic polynomial of `S`, a rational polynomial of degree `n`. Since `ℚ` is perfect, a
root of multiplicity greater than half the degree is rational
(`Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`). The eigenspace has
dimension at least `2`, so it contains a nonzero vector `v` whose coordinates sum to `0`, and the
adjacency matrix `A` acts on `v` by `(-1 - θ) / 2`, since `S v = -v - 2 A v`. This is a rational
eigenvalue of an integer matrix, hence an integer `k`, and `θ = -(2k + 1)` is odd.

This is the integrality step of Neumann's theorem on equiangular lines
(`TauCeti.IsEquiangular.exists_odd_mul_eq_one`).

## Main results

* `SimpleGraph.exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix`: a real
  Seidel eigenvalue of a graph on at least two vertices whose eigenspace has dimension more than
  half the number of vertices is an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, authors' version,
  https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf, Theorem 10.6.4a, p. 158.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512,
  Theorem 3.4 (due to P. M. Neumann).
-/

public section

open Matrix

namespace SimpleGraph

/-- A rational number that is integral over `ℤ` as a real number is an integer. -/
private theorem exists_intCast_eq_of_isIntegral_ratCast {q : ℚ} (h : IsIntegral ℤ (q : ℝ)) :
    ∃ k : ℤ, (k : ℚ) = q := by
  rw [isIntegral_ratCast_iff] at h
  simpa using IsIntegrallyClosed.isIntegral_iff.1 h

/-- **Seidel eigenvalues of large multiplicity are odd integers.** If a real eigenvalue `θ` of the
Seidel matrix of a graph on `n ≥ 2` vertices has an eigenspace of dimension greater than `n / 2`,
then `θ` is an odd integer.

The hypothesis `1 < n` is needed: on one vertex the Seidel matrix is `0`, whose eigenvalue `0`
has multiplicity `1 > 1 / 2`. -/
theorem exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hcard : 1 < Fintype.card V)
    (h : Fintype.card V <
      2 * Module.finrank ℝ (Module.End.eigenspace (G.seidelMatrix ℝ).mulVecLin θ)) :
    ∃ k : ℤ, Odd k ∧ θ = k := by
  rw [← seidelMatrix_map ℚ G (algebraMap ℚ ℝ)] at h
  -- The eigenvalue is rational.
  obtain ⟨q, rfl⟩ := (G.seidelMatrix ℚ).mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace h
  -- It has an eigenvector whose coordinates sum to `0`.
  obtain ⟨v, hvW, hv0, hsum⟩ := Submodule.exists_mem_ne_zero_sum_eq_zero
    (Module.End.eigenspace ((G.seidelMatrix ℚ).map (algebraMap ℚ ℝ)).mulVecLin
      (algebraMap ℚ ℝ q)) (by omega)
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, seidelMatrix_map] at hvW
  have h2 := two_nsmul_adjMatrix_mulVec_eq_smul_of_seidelMatrix_mulVec_eq_smul ℝ hsum hvW
  -- The adjacency matrix acts on it by `(-1 - q) / 2`.
  have hA : ((G.adjMatrix ℤ).map (algebraMap ℤ ℝ)).mulVecLin v =
      (((-1 - q) / 2 : ℚ) : ℝ) • v := by
    rw [mulVecLin_apply, adjMatrix_map]
    have h3 : G.adjMatrix ℝ *ᵥ v = ((2 : ℝ)⁻¹ * (-1 - algebraMap ℚ ℝ q)) • v := by
      rw [mul_smul, ← h2, two_nsmul, ← two_smul ℝ, smul_smul]
      simp
    rw [h3]
    congr 1
    rw [eq_ratCast]
    push_cast
    ring
  have hev : Module.End.HasEigenvalue ((G.adjMatrix ℤ).map (algebraMap ℤ ℝ)).mulVecLin
      (((-1 - q) / 2 : ℚ) : ℝ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hA, hv0⟩
  -- A rational eigenvalue of an integer matrix is an integer.
  obtain ⟨k, hk⟩ := exists_intCast_eq_of_isIntegral_ratCast (isIntegral_of_hasEigenvalue_map hev)
  refine ⟨-(2 * k + 1), (odd_two_mul_add_one k).neg, ?_⟩
  have hq : q = -(2 * k + 1) := by linarith
  rw [hq]
  simp

end SimpleGraph
