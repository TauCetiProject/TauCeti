/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Numbered simple-root coefficients in type E₈

Since E₈ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e8Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VII.
The comparison follows the existing `simpleRootCoefficients_E6` construction.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₈ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E8 (ht : E8.Valid) (k : Fin 240) :
    E8.simpleRootCoefficients ht k = e8Coroot k := by
  apply (E8.simpleRootCoefficients_eq_iff ht).2
  have h : Matrix.vecMul (e8Coroot k) (CartanMatrix.E 8) = e8Root k := by
    rw [e8Root_eq_mulVec, ← Matrix.vecMul_transpose, (CartanMatrix.E_isSymm 8).eq]
  simpa +instances only [rank, numRoots, cartanMatrix_E8, simplyConnectedRootDatum_E8,
    e8SimplyConnectedRootDatum_root] using h

end TauCeti.DynkinType
