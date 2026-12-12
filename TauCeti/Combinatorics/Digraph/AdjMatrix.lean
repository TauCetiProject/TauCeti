/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Adjacency matrices of digraphs

The adjacency matrix of a digraph has entry one on its arcs and zero elsewhere. Restricting to
an induced digraph takes the corresponding principal submatrix. For tournaments this is also
called the dominance matrix.
-/

public section

namespace Digraph

variable {V R : Type*} (D : Digraph V) [DecidableRel D.Adj]

/-- The adjacency matrix of a digraph, with entry one precisely on its arcs. -/
def adjMatrix (R : Type*) [Zero R] [One R] : Matrix V V R :=
  Matrix.of fun i j => if D.Adj i j then 1 else 0

@[simp]
theorem adjMatrix_apply [Zero R] [One R] (i j : V) :
    D.adjMatrix R i j = if D.Adj i j then 1 else 0 :=
  (rfl)

/-- The adjacency matrix of an induced digraph is the corresponding principal submatrix. -/
@[simp]
theorem adjMatrix_induce [Zero R] [One R] (S : Set V) :
    (D.induce S).adjMatrix R = (D.adjMatrix R).submatrix Subtype.val Subtype.val := by
  ext
  simp

end Digraph
