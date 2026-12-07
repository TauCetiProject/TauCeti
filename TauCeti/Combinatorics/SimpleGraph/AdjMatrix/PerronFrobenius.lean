/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Irreducible
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius for graphs

For a finite simple graph `G` on a nonempty vertex type, the largest adjacency eigenvalue
`θ₁ = SimpleGraph.largestEigenvalue G` has a nonzero eigenvector with nonnegative entries. If `G`
is connected, `θ₁` is a simple eigenvalue with an eigenvector whose entries are all strictly
positive, and every nonzero nonnegative eigenvector belongs to `θ₁` and is positive.

## Main statements

* `SimpleGraph.exists_nonneg_mulVec_eq_largestEigenvalue_smul`: `θ₁` has a nonzero nonnegative
  eigenvector.
* `SimpleGraph.Connected.eigenvalue_eq_of_nonneg`: for a connected graph, a nonzero nonnegative
  eigenvector belongs to `θ₁` and is positive.
* `SimpleGraph.Connected.perronFrobenius`: for a connected graph, `θ₁` has multiplicity `1` in
  the adjacency spectrum and a positive eigenvector.

The index of a `k`-regular graph is `SimpleGraph.IsRegularOfDegree.largestEigenvalue_eq`.

## Implementation notes

The nonnegative eigenvector is the entrywise absolute value of a unit eigenvector for `θ₁`: its
Rayleigh quotient is at least `θ₁`, hence equal to `θ₁`. On at least two vertices the adjacency
matrix of a connected graph is irreducible (`SimpleGraph.isIrreducible_adjMatrix_iff`), and the
Perron–Frobenius theorem for irreducible matrices
(`Matrix.IsIrreducible.exists_mulVec_eq_smul`,
`Matrix.IsIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul`,
`Matrix.IsIrreducible.rootMultiplicity_charpoly_eq_one`) gives the rest. The graph on one vertex
is checked directly.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Theorem 2.2.1, p. 22, and Proposition 3.1.1, p. 33.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 1.3.6, p. 15.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- On a nonempty vertex type, the largest adjacency eigenvalue `θ₁` has a nonzero eigenvector
with nonnegative entries. -/
theorem exists_nonneg_mulVec_eq_largestEigenvalue_smul [Nonempty V] :
    ∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ G.adjMatrix ℝ *ᵥ v = G.largestEigenvalue • v := by
  obtain ⟨u, hu⟩ := (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  let i : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let x : V → ℝ := u i
  have hx : G.adjMatrix ℝ *ᵥ x = G.largestEigenvalue • x := by
    rw [largestEigenvalue_def, adjEigenvalues_def]
    exact hu i
  have hunit : x ⬝ᵥ x = 1 := by
    simpa only [dotProduct, pow_two, x, u.norm_eq_one, one_mul] using
      (EuclideanSpace.real_norm_sq_eq (u i)).symm
  let y : V → ℝ := fun v ↦ |x v|
  have hy : y ⬝ᵥ y = 1 := by simpa only [dotProduct, y, abs_mul_abs_self] using hunit
  have hform : |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) :=
    (G.adjMatrix ℝ).abs_dotProduct_mulVec_le_of_abs_le
      (fun v w ↦ (abs_of_nonneg (G.adjMatrix_apply_nonneg v w)).le) x x
  rw [hx, dotProduct_smul, smul_eq_mul, hunit, mul_one] at hform
  refine ⟨y, fun v ↦ abs_nonneg (x v), fun h ↦ by simp [h] at hy, ?_⟩
  refine (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff y).1
    (le_antisymm (G.dotProduct_mulVec_adjMatrix_le y) ?_)
  rw [hy, mul_one]
  exact (le_abs_self _).trans hform

/-- **Nonnegative eigenvectors of a connected graph.** If `G` is connected, every nonzero
nonnegative eigenvector of the adjacency matrix belongs to the largest eigenvalue `θ₁` and has
strictly positive entries. -/
theorem Connected.eigenvalue_eq_of_nonneg [Nonempty V] (hG : G.Connected) {v : V → ℝ}
    {θ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0) (h : G.adjMatrix ℝ *ᵥ v = θ • v) :
    θ = G.largestEigenvalue ∧ ∀ x, 0 < v x := by
  obtain ⟨w, hw, hw0, hAw⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- On one vertex the adjacency matrix is zero, so every eigenvalue is `0`.
    have hA : G.adjMatrix ℝ = 0 := by
      ext a b
      simp [adjMatrix_apply, Subsingleton.elim a b]
    have key (t : ℝ) (u : V → ℝ) (hu : u ≠ 0) (hAu : G.adjMatrix ℝ *ᵥ u = t • u) : t = 0 := by
      rw [hA, zero_mulVec, eq_comm, smul_eq_zero] at hAu
      exact hAu.resolve_right hu
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    exact ⟨(key θ v hv0 h).trans (key _ w hw0 hAw).symm,
      fun y ↦ Subsingleton.elim x y ▸ (hv x).lt_of_ne' hx⟩
  · have hA := (isIrreducible_adjMatrix_iff (R := ℝ)).2 hG
    obtain ⟨r, -, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
    obtain ⟨c, hc, hvc⟩ := hA.exists_pos_eq_smul_of_mulVec_eq_smul hu hAu hv hv0 h
    refine ⟨(hA.eq_of_mulVec_eq_smul_of_nonneg hu hAu hv hv0 h).trans
      (hA.eq_of_mulVec_eq_smul_of_nonneg hu hAu hw hw0 hAw).symm, fun x ↦ ?_⟩
    rw [hvc, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (hu x)

/-- **Perron–Frobenius for connected graphs.** If `G` is connected, the largest adjacency
eigenvalue `θ₁` is a simple eigenvalue, of multiplicity `1` in the adjacency spectrum, with an
eigenvector whose entries are all strictly positive. -/
theorem Connected.perronFrobenius [Nonempty V] (hG : G.Connected) :
    G.adjSpectrum.count G.largestEigenvalue = 1 ∧
      ∃ v : V → ℝ, (∀ x, 0 < v x) ∧ G.adjMatrix ℝ *ᵥ v = G.largestEigenvalue • v := by
  obtain ⟨w, hw, hw0, hAw⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  have hpos := (hG.eigenvalue_eq_of_nonneg hw hw0 hAw).2
  refine ⟨?_, w, hpos, hAw⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine le_antisymm ?_ (Multiset.one_le_count_iff_mem.2 G.largestEigenvalue_mem_adjSpectrum)
    exact (Multiset.count_le_card _ _).trans
      (G.card_adjSpectrum.trans_le (Fintype.card_le_one_iff_subsingleton.2 hV))
  · rw [adjSpectrum_eq_roots_charpoly, count_roots]
    exact ((isIrreducible_adjMatrix_iff (R := ℝ)).2 hG).rootMultiplicity_charpoly_eq_one hpos hAw

end SimpleGraph
