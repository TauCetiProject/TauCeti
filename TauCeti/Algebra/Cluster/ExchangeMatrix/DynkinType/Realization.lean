/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Symmetrizable
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exchange matrices realizing a Dynkin type

Every valid `TauCeti.DynkinType` `t` is realized by an exchange matrix: there is a bipartite
square exchange matrix whose Cartan companion is `t.cartanMatrixᵀ`, which is of finite type and
has a connected diagram. Here `t.cartanMatrix` uses the Bourbaki `(αᵢ, αⱼ^∨)` convention, whereas
the Cartan companion of an exchange matrix follows Fomin–Zelevinsky, whose Cartan matrix of
type `t` is the transpose `t.cartanMatrixᵀ`.

The matrix is the bipartite exchange matrix of the symmetrizable datum
`t.toSymmetrizableDatumTranspose`, for a two-colouring of its diagram, which exists because the
diagram of a finite-type matrix is acyclic.

## Main results

* `TauCeti.DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose`: every valid
  `DynkinType` is realized by a bipartite connected finite-type exchange matrix.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

/-- **Realization of every valid Dynkin type.** Each `t : DynkinType` with `t.Valid` admits a
bipartite exchange matrix whose Cartan companion is `t.cartanMatrixᵀ`, which is of finite type
and has a connected diagram. -/
theorem exists_exchangeMatrix_cartanCompanion_eq_transpose (t : DynkinType) (ht : t.Valid) :
    ∃ B : ExchangeMatrix (Function.Embedding.refl (Fin t.rank)),
      B.matrix.cartanCompanion = t.cartanMatrixᵀ ∧
        B.matrix.IsBipartite ∧
        IsFiniteType B.matrix.cartanCompanion ∧
        (diagramGraph B.matrix.cartanCompanion).Connected := by
  have hft : IsFiniteType t.cartanMatrixᵀ := t.isFiniteType_cartanMatrix.transpose
  have hcol : (diagramGraph t.toSymmetrizableDatumTranspose.cartan).Coloring Bool := by
    rw [toSymmetrizableDatumTranspose_cartan]
    exact hft.isAcyclic_diagramGraph.colorable_two.toColoring (α := Bool) (by simp)
  refine ⟨t.toSymmetrizableDatumTranspose.bipartiteExchangeMatrix hcol,
    by simp, by simp, by simpa using hft, ?_⟩
  simp only [SymmetrizableDatum.bipartiteExchangeMatrix_matrix,
    SymmetrizableDatum.cartanCompanion_bipartiteMatrix, toSymmetrizableDatumTranspose_cartan,
    diagramGraph_transpose]
  exact connected_diagramGraph_cartanMatrix ht

end TauCeti.DynkinType
