/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

/-!
# Indecomposable generalized Cartan matrices and connected diagrams

`Matrix.IsIndecomposable` is a condition on the zero pattern of a matrix, and the diagram
`TauCeti.diagramGraph` joins two distinct indices when both entries of the transposed pair are
nonzero. For a generalized Cartan matrix one of these entries is zero exactly when the other is, so
on a nonempty finite index type the matrix is indecomposable exactly when its diagram is connected.

## Main results

* `Matrix.IsGeneralizedCartan.connected_diagramGraph_iff`: on a finite index type, the diagram of a
  generalized Cartan matrix is connected if and only if the index type is nonempty and the matrix is
  indecomposable.
-/

public section

namespace TauCeti

variable {B : Type*} {M : Matrix B B ℤ}

/-- On a finite index type, the diagram of a generalized Cartan matrix is connected if and only if
the index type is nonempty and the matrix is indecomposable. -/
theorem _root_.Matrix.IsGeneralizedCartan.connected_diagramGraph_iff [Finite B]
    (hM : M.IsGeneralizedCartan) :
    (diagramGraph M).Connected ↔ Nonempty B ∧ M.IsIndecomposable := by
  rw [SimpleGraph.connected_iff, and_comm, Matrix.isIndecomposable_iff_reflTransGen]
  refine and_congr_right fun _ ↦ ⟨fun hpre i j ↦ ?_, fun hind i j ↦ ?_⟩
  · obtain ⟨w⟩ := hpre i j
    induction w with
    | nil => exact .refl
    | @cons u v z hadj _ ih =>
      exact Relation.ReflTransGen.head (diagramGraph_adj.mp hadj).2.1 ih
  · induction hind i j with
    | refl => exact .refl _
    | @tail k l _ hkl ih =>
      rcases eq_or_ne k l with rfl | hne
      · exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          (diagramGraph_adj.mpr ⟨hne, hkl, (hM.zero_comm k l).not.mp hkl⟩))

end TauCeti
