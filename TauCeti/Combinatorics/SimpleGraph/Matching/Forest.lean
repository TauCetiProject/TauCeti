/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Matching.Charpoly

/-!
# Matchings in forests

- `SimpleGraph.IsAcyclic.eq_bot_of_isCycles`: a finite acyclic graph satisfying `IsCycles`
  has no edges.
- `SimpleGraph.IsAcyclic.eq_of_isPerfectMatching`: a finite forest has at most one perfect
  matching.
- `SimpleGraph.IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial`: for a finite forest, the
  characteristic polynomial of the adjacency matrix equals its matching polynomial.

The last identity means that questions about the matching polynomial of a tree can be studied
using its adjacency eigenvalues. No connectedness or nonemptiness is required.
Every signing of a forest has the same characteristic polynomial, so the Godsil–Gutman
average is already the unsigned characteristic polynomial.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.3.2.
-/

public section

open scoped symmDiff

open Polynomial

namespace SimpleGraph

section PerfectMatching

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

end PerfectMatching

section MatchingPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The adjacency characteristic polynomial of a finite forest is its matching polynomial. -/
theorem IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial (hG : G.IsAcyclic) :
    (G.adjMatrix ℤ).charpoly = G.matchingPolynomial := by
  have h := G.sum_charpoly_signedAdjMatrix
  simp_rw [hG.charpoly_signedAdjMatrix] at h
  have hn : (Polynomial.C ((2 : ℤ) ^ Fintype.card G.edgeSet) : ℤ[X]) ≠ 0 := by
    simp
  apply mul_left_cancel₀ hn
  simpa [Polynomial.smul_eq_C_mul] using h

end MatchingPolynomial

end SimpleGraph
