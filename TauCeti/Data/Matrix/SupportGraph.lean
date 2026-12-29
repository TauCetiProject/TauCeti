/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Order.Partition.Setoid
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Setoid

/-!
# The bipartite support graph of a matrix

The nonzero entries of a rectangular matrix define a simple graph on the disjoint union of
its row and column types. `Matrix.supportGraph` joins a row and a column exactly when their
entry is nonzero, and has no edges between two rows or between two columns. The entries need
only have a zero element.

For finitely many rows and columns, `Matrix.supportPartition` is the partition of the rows and
columns together into the connected components of this graph.
-/

public section

namespace Matrix

variable {ι κ : Type*}

section SupportGraph

variable {R : Type*} [Zero R]

/-- The bipartite support graph of a matrix: a row and a column are adjacent exactly when
their matrix entry is nonzero. Rows and columns are separate vertex types even for a square
matrix. -/
def supportGraph (K : Matrix ι κ R) : SimpleGraph (ι ⊕ κ) where
  Adj
    | .inl i, .inr j => K i j ≠ 0
    | .inr j, .inl i => K i j ≠ 0
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) <;> simp_all⟩
  loopless := ⟨by rintro (_ | _) <;> simp⟩

@[simp]
theorem supportGraph_adj_inl_inr (K : Matrix ι κ R) (i : ι) (j : κ) :
    K.supportGraph.Adj (.inl i) (.inr j) ↔ K i j ≠ 0 := (Iff.rfl)

@[simp]
theorem supportGraph_adj_inr_inl (K : Matrix ι κ R) (j : κ) (i : ι) :
    K.supportGraph.Adj (.inr j) (.inl i) ↔ K i j ≠ 0 := (Iff.rfl)

@[simp]
theorem supportGraph_not_adj_inl_inl (K : Matrix ι κ R) (i i' : ι) :
    ¬K.supportGraph.Adj (.inl i) (.inl i') := by simp [supportGraph]

@[simp]
theorem supportGraph_not_adj_inr_inr (K : Matrix ι κ R) (j j' : κ) :
    ¬K.supportGraph.Adj (.inr j) (.inr j') := by simp [supportGraph]

end SupportGraph

section SupportPartition

variable {R : Type*} [Zero R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The **support partition** of a matrix: the partition of the rows and columns together into the
connected components of the bipartite graph `Matrix.supportGraph` of the nonzero entries. -/
noncomputable def supportPartition (K : Matrix ι κ R) :
    Finpartition (Finset.univ : Finset (ι ⊕ κ)) :=
  K.supportGraph.reachableSetoid.blocks

/-- The support partition consists of the classes of the reachability relation of the support
graph. -/
theorem supportPartition_def (K : Matrix ι κ R) :
    K.supportPartition = K.supportGraph.reachableSetoid.blocks :=
  (rfl)

/-- Two rows or columns lie in the same part of the support partition exactly when they are
connected in the support graph. -/
@[simp]
theorem mem_part_supportPartition {K : Matrix ι κ R} {v w : ι ⊕ κ} :
    w ∈ K.supportPartition.part v ↔ K.supportGraph.Reachable v w := by
  rw [supportPartition_def, Setoid.mem_part_blocks, SimpleGraph.reachableSetoid_apply]

end SupportPartition

end Matrix
