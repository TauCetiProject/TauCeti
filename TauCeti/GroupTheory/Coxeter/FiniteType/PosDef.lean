/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Graph
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Geometric

/-!
# Positive definiteness of the finite Coxeter types

The canonical form of each standard matrix is positive definite, even outside
the valid ranges. For valid types we combine this with connectivity
(Davis, *The Geometry and Topology of Coxeter Groups*, Lemma C.2.1 and Table C.1).
For a Dynkin type its Gram matrix is a diagonal rescaling of the symmetrized
Cartan matrix. For I, H₃ and H₄ the leading minors give positivity directly.
-/

public section

namespace TauCeti.FiniteCoxeterType

/-- The geometric form is positive definite even for the degenerate parameters. -/
theorem geometricForm_posDef (t : FiniteCoxeterType) :
    t.coxeterMatrix.geometricForm.toQuadraticMap.PosDef := by
  rw [CoxeterMatrix.geometricForm_posDef_iff_posDef_geometricGram]
  cases t with
  | H3 => simpa using CoxeterMatrix.posDef_geometricGram_H₃
  | H4 => simpa using CoxeterMatrix.posDef_geometricGram_H₄
  | I m => simpa using CoxeterMatrix.posDef_geometricGram_I (m - 2)
  | A n => simpa using (DynkinType.A n).posDef_geometricGram
  | B n => simpa using (DynkinType.B n).posDef_geometricGram
  | D n => simpa using (DynkinType.D n).posDef_geometricGram
  | E6 => simpa using DynkinType.E6.posDef_geometricGram
  | E7 => simpa using DynkinType.E7.posDef_geometricGram
  | E8 => simpa using DynkinType.E8.posDef_geometricGram
  | F4 => simpa using DynkinType.F4.posDef_geometricGram

/-- Every valid finite Coxeter type has connected Coxeter graph and positive definite
geometric form (Davis, Lemma C.2.1). -/
theorem connected_graph_and_posDef (t : FiniteCoxeterType) (ht : t.Valid) :
    t.coxeterMatrix.graph.Connected ∧
      t.coxeterMatrix.geometricForm.toQuadraticMap.PosDef :=
  ⟨connected_graph ht, t.geometricForm_posDef⟩

end TauCeti.FiniteCoxeterType
