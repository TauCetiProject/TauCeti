/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Numbered simple-root coefficients in type E₇

Since E₇ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e7Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VI.
The comparison follows the existing `simpleRootCoefficients_E6` construction.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₇ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E7 (ht : E7.Valid) (k : Fin 126) :
    E7.simpleRootCoefficients ht k = e7Coroot k := by
  apply (E7.simpleRootCoefficients_eq_iff ht).2
  have h : Matrix.vecMul (e7Coroot k) (CartanMatrix.E 7) = e7Root k := by
    rw [e7Root_eq_mulVec, ← Matrix.vecMul_transpose, (CartanMatrix.E_isSymm 7).eq]
  simpa +instances only [rank, numRoots, cartanMatrix_E7, simplyConnectedRootDatum_E7,
    e7SimplyConnectedRootDatum_root] using h

end TauCeti.DynkinType
