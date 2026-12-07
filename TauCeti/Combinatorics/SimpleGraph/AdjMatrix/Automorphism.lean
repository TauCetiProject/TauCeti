/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Graph automorphisms and adjacency matrices

Using Mathlib's `SimpleGraph.adjMatrix` and `Equiv.Perm.permMatrix`,
`SimpleGraph.permMatrix_mul_adjMatrix_comm_iff` characterizes automorphisms of a finite
simple graph as the vertex permutations whose matrices commute with its adjacency matrix.
-/

public section

namespace SimpleGraph

/-- Over a nontrivial coefficient semiring (not necessarily associative), the permutation matrix of
`σ` commutes with the adjacency matrix of `G` exactly when `σ` preserves adjacency.
See Biggs, *Algebraic Graph Theory*, Proposition 15.2, and Brouwer–Haemers,
*Spectra of Graphs*, §1.6. -/
theorem permMatrix_mul_adjMatrix_comm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [NonAssocSemiring R] [Nontrivial R]
    (σ : Equiv.Perm V) :
    σ.permMatrix R * G.adjMatrix R = G.adjMatrix R * σ.permMatrix R ↔
      ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  constructor
  · intro h x y
    have hxy : G.adjMatrix R (σ x) (σ y) = G.adjMatrix R x y := by
      simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using
        congrArg (fun M : Matrix V V R => M x (σ y)) h
    have hOne : (G.adjMatrix R (σ x) (σ y) = 1) = (G.adjMatrix R x y = 1) :=
      congrArg (fun a : R => a = 1) hxy
    simpa only [adjMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, eq_iff_iff]
      using hOne
  · intro h
    ext x y
    have hxy : G.Adj (σ x) y ↔ G.Adj x (σ.symm y) := by
      simpa only [Equiv.apply_symm_apply] using h x (σ.symm y)
    simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, hxy]

end SimpleGraph
