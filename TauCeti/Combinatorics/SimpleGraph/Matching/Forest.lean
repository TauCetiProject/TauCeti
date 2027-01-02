/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Matching.Charpoly
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Forest
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Analysis.Polynomial.Interlacing.Basic

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Matchings in forests

- `SimpleGraph.IsAcyclic.eq_bot_of_isCycles`: a finite acyclic graph satisfying `IsCycles`
  has no edges.
- `SimpleGraph.IsAcyclic.eq_of_isPerfectMatching`: a finite forest has at most one perfect
  matching.
- `SimpleGraph.IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial`: for a finite forest, the
  characteristic polynomial of the adjacency matrix equals its matching polynomial.
- `SimpleGraph.charpoly_adjMatrix_eq_matchingPolynomial_iff`: conversely, equality holds only for
  forests.
- `SimpleGraph.IsAcyclic.splits_matchingPolynomial`: the matching polynomial of a finite forest
  splits over `ℝ`.
- `SimpleGraph.IsAcyclic.interlaces_sortedRoots_matchingPolynomial_induce`: for every set `s` of
  vertices of a finite forest, the sorted real roots of the matching polynomial of the induced
  forest on `s` interlace those of the forest. For `s` the complement of a vertex `v`, this is
  the Heilmann–Lieb interlacing of the roots of `μ(G − v)` with those of `μ(G)`.
- `SimpleGraph.IsAcyclic.count_zero_adjSpectrum`: for a forest, `0` has multiplicity `n - 2ν` in
  the adjacency spectrum, stated as `count 0 + 2ν = n` in `ℕ∞`.
- `SimpleGraph.IsAcyclic.det_adjMatrix`: for a forest, `det A = (-1)^(n/2)` if it has a perfect
  matching and `det A = 0` otherwise, over every commutative ring.
- `SimpleGraph.IsAcyclic.isUnit_adjMatrix_iff`, `SimpleGraph.IsAcyclic.det_adjMatrix_ne_zero_iff`:
  over a nontrivial commutative ring, the adjacency matrix of a forest is invertible, and its
  determinant is nonzero, exactly when the forest has a perfect matching.
- `SimpleGraph.IsAcyclic.norm_le_of_isRoot_matchingPolynomial`: if every vertex of a forest has
  degree at most `d` and `d ≥ 2`, every root `x` of its matching polynomial, in any normed field,
  satisfies `‖x‖ ≤ 2 √(d - 1)`.

Consequently identities about the matching polynomial of a tree can be studied using its
adjacency eigenvalues. No connectedness or nonemptiness is required. In particular, real-rootedness
and interlacing for forests are the spectral theorem and Cauchy interlacing for the adjacency
matrix and its principal submatrices.

Every signing of a forest has the same characteristic polynomial, so the Godsil–Gutman
average is already the unsigned characteristic polynomial.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.3.2.
* O. J. Heilmann, E. H. Lieb, *Theory of monomer-dimer systems*, Comm. Math. Phys. 25 (1972),
  190–232, for real-rootedness and interlacing of matching polynomials.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer 2014, Lemma 3.32, p. 42.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan graphs
  of all degrees*, Ann. of Math. 182 (2015), Theorem 3.2, for the root bound `2 √(d - 1)`.

The nullity is adapted from lean-ASGT, <https://github.com/bjbraams/lean-ASGT>,
file `ASGT/GraphPolynomials/Matching.lean` (`IsAcyclic.count_zero_adjSpectrum`), where
the matching number is a natural number defined through finsets of edges.
-/

public section

open scoped symmDiff

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite acyclic graph satisfying `IsCycles` has no edges. -/
theorem IsAcyclic.eq_bot_of_isCycles [Finite V] (hG : G.IsAcyclic)
    (hCycles : G.IsCycles) : G = ⊥ := by
  apply eq_bot_iff_forall_not_adj.mpr
  intro v w hadj
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hadj)
    (hCycles.reachable_deleteEdges hadj)

/-- If `G` is a finite acyclic graph and `M` and `N` are perfect matchings of `G`, then
`M = N`. -/
theorem IsAcyclic.eq_of_isPerfectMatching [Finite V] (hG : G.IsAcyclic)
    {M N : G.Subgraph} (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching) : M = N := by
  let D := M.spanningCoe ∆ N.spanningCoe
  have hD : D.IsCycles := hM.symmDiff_isCycles hN
  have hle : D ≤ G :=
    symmDiff_le_sup.trans (sup_le M.spanningCoe_le N.spanningCoe_le)
  have hforest : D.IsAcyclic := hG.anti hle
  have hbot : D = ⊥ := hforest.eq_bot_of_isCycles hD
  have hverts : M.verts = N.verts := hM.2.verts_eq_univ.trans hN.2.verts_eq_univ.symm
  have hadj : M.Adj = N.Adj := Subgraph.spanningCoe_inj.mp (symmDiff_eq_bot.mp hbot)
  exact Subgraph.ext hverts hadj

section Fintype

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The adjacency characteristic polynomial of a finite forest is its matching polynomial. -/
theorem IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial (hG : G.IsAcyclic) :
    (G.adjMatrix ℤ).charpoly = G.matchingPolynomial := by
  have h := G.sum_charpoly_signedAdjMatrix
  simp_rw [hG.charpoly_signedAdjMatrix] at h
  have hn : (Polynomial.C ((2 : ℤ) ^ Fintype.card G.edgeSet) : ℤ[X]) ≠ 0 := by
    simp
  apply mul_left_cancel₀ hn
  simpa [Polynomial.smul_eq_C_mul] using h

/-- **The forest theorem.** The adjacency characteristic polynomial of a finite graph is its
matching polynomial exactly when the graph is a forest. -/
theorem charpoly_adjMatrix_eq_matchingPolynomial_iff :
    (G.adjMatrix ℤ).charpoly = G.matchingPolynomial ↔ G.IsAcyclic :=
  ⟨fun h ↦ not_not.1 fun hG ↦ charpoly_adjMatrix_ne_matchingPolynomial hG h,
    IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial⟩

/-- **The nullity of a forest.** For a forest on `n` vertices with matching number `ν`, the
eigenvalue `0` has multiplicity `n - 2ν` in the adjacency spectrum; stated in `ℕ∞` without
subtraction. -/
theorem IsAcyclic.count_zero_adjSpectrum (hG : G.IsAcyclic) :
    (G.adjSpectrum.count 0 : ℕ∞) + 2 * G.matchingNum = Fintype.card V := by
  rw [G.adjSpectrum_eq_roots, hG.charpoly_adjMatrix_eq_matchingPolynomial, count_roots,
    ← map_zero (Int.castRingHom ℝ), ← eq_rootMultiplicity_map Int.cast_injective,
    rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_matchingPolynomial,
    Nat.card_eq_fintype_card]

open Classical in
/-- **The determinant of a forest.** For a forest on `n` vertices, the determinant of the
adjacency matrix over any commutative ring is `(-1)^(n/2)` if the forest has a perfect matching,
and `0` otherwise. -/
theorem IsAcyclic.det_adjMatrix {R : Type*} [CommRing R] (hG : G.IsAcyclic) :
    (G.adjMatrix R).det =
      if ∃ M : G.Subgraph, M.IsPerfectMatching then (-1) ^ (Fintype.card V / 2) else 0 := by
  -- Over `ℤ`: `det A = (-1)^n χ(0)` and `χ = μ`, whose constant term counts perfect matchings.
  have hZ : (G.adjMatrix ℤ).det =
      if ∃ M : G.Subgraph, M.IsPerfectMatching then (-1) ^ (Fintype.card V / 2) else 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hG.charpoly_adjMatrix_eq_matchingPolynomial,
      coeff_zero_matchingPolynomial, Nat.card_eq_fintype_card]
    split_ifs with h
    · obtain ⟨M, hM⟩ := h
      have h1 : {M : G.Subgraph | M.IsPerfectMatching}.ncard = 1 := Set.ncard_eq_one.2
        ⟨M, Set.eq_singleton_iff_unique_mem.2 ⟨hM, fun N hN ↦ hG.eq_of_isPerfectMatching hN hM⟩⟩
      rw [h1, hM.even_card.neg_one_pow, Nat.cast_one, mul_one, one_mul]
    · have h0 : {M : G.Subgraph | M.IsPerfectMatching} = ∅ :=
        Set.eq_empty_of_forall_notMem fun M hM ↦ h ⟨M, hM⟩
      rw [h0, Set.ncard_empty, Nat.cast_zero, mul_zero, mul_zero]
  rw [← G.adjMatrix_map (Int.castRingHom R), ← RingHom.mapMatrix_apply, ← RingHom.map_det, hZ]
  split_ifs <;> simp

/-- **Nonsingular forests.** Over a nontrivial commutative ring, the adjacency matrix of a forest
is invertible if and only if the forest has a perfect matching. In particular a tree has a
nonsingular adjacency matrix exactly when it has a perfect matching. -/
theorem IsAcyclic.isUnit_adjMatrix_iff {R : Type*} [CommRing R] [Nontrivial R]
    (hG : G.IsAcyclic) : IsUnit (G.adjMatrix R) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [Matrix.isUnit_iff_isUnit_det, hG.det_adjMatrix]
  split_ifs with h
  · exact iff_of_true (isUnit_neg_one.pow _) h
  · exact iff_of_false not_isUnit_zero h

/-- Over a nontrivial commutative ring, the determinant of the adjacency matrix of a forest is
nonzero if and only if the forest has a perfect matching. -/
theorem IsAcyclic.det_adjMatrix_ne_zero_iff {R : Type*} [CommRing R] [Nontrivial R]
    (hG : G.IsAcyclic) : (G.adjMatrix R).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [hG.det_adjMatrix]
  split_ifs with h
  · exact iff_of_true (isUnit_neg_one.pow _).ne_zero h
  · exact iff_of_false (not_not.2 rfl) h

/-- The adjacency characteristic polynomial of a finite forest over any commutative ring is the
image of its matching polynomial. -/
theorem IsAcyclic.charpoly_adjMatrix_eq_map_matchingPolynomial {R : Type*} [CommRing R]
    (hG : G.IsAcyclic) :
    (G.adjMatrix R).charpoly = G.matchingPolynomial.map (Int.castRingHom R) := by
  rw [← hG.charpoly_adjMatrix_eq_matchingPolynomial, ← Matrix.charpoly_map, adjMatrix_map]

omit [DecidableEq V] in
/-- **The root bound for forests.** If every vertex of a finite forest has degree at most `d` and
`d ≥ 2`, every root `x` of its matching polynomial in a normed field satisfies
`‖x‖ ≤ 2 √(d - 1)`. The roots are the adjacency eigenvalues, which
`SimpleGraph.IsAcyclic.norm_le_of_adjMatrix_mulVec_eq_smul` bounds. -/
theorem IsAcyclic.norm_le_of_isRoot_matchingPolynomial {𝕜 : Type*} [NormedField 𝕜]
    (hG : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {x : 𝕜}
    (hx : (G.matchingPolynomial.map (Int.castRingHom 𝕜)).IsRoot x) :
    ‖x‖ ≤ 2 * √((d : ℝ) - 1) := by
  classical
  rw [← hG.charpoly_adjMatrix_eq_map_matchingPolynomial,
    Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul] at hx
  obtain ⟨z, hz, hAz⟩ := hx
  exact hG.norm_le_of_adjMatrix_mulVec_eq_smul hd hdeg hz hAz

end Fintype

variable [Finite V]

/-- **Real-rootedness for forests.** The matching polynomial of a finite forest splits over `ℝ`:
it is the characteristic polynomial of the real symmetric adjacency matrix. -/
theorem IsAcyclic.splits_matchingPolynomial (hG : G.IsAcyclic) :
    (G.matchingPolynomial.map (Int.castRingHom ℝ)).Splits := by
  classical
  have := Fintype.ofFinite V
  rw [← hG.charpoly_adjMatrix_eq_map_matchingPolynomial]
  exact (G.isHermitian_adjMatrix ℝ).splits_charpoly

/-- **Interlacing for forests.** For every set `s` of vertices of a finite forest `G`, the sorted
real roots of the matching polynomial of the induced forest `G[s]` interlace those of the matching
polynomial of `G`: with `n = |V|` and `m = |s|`, the `i`-th largest root of `μ(G[s])` lies
between the `i`-th and the `(i + n - m)`-th largest roots of `μ(G)`. For `s = {v}ᶜ` this is the
interlacing of the roots of `μ(G − v)` with those of `μ(G)`. -/
theorem IsAcyclic.interlaces_sortedRoots_matchingPolynomial_induce (hG : G.IsAcyclic)
    (s : Set V) :
    TauCeti.Interlaces ((G.induce s).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get
      (G.matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get := by
  classical
  have := Fintype.ofFinite V
  rw [← hG.charpoly_adjMatrix_eq_map_matchingPolynomial,
    ← (hG.induce s).charpoly_adjMatrix_eq_map_matchingPolynomial, ← submatrix_adjMatrix_induce]
  exact (G.isHermitian_adjMatrix ℝ).interlaces_sortedRoots_charpoly_submatrix
    (Function.Embedding.subtype _)

end SimpleGraph
