/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.HighestRoot

/-!
# Numbered simple-root coefficients in type E₆

Since E₆ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e6Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate V. They are bounded by the
coefficients `(1, 2, 2, 3, 2, 1)` of the highest root.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₆ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E6 (ht : E6.Valid) (k : Fin 72) :
    E6.simpleRootCoefficients ht k = e6Coroot k := by
  apply (E6.simpleRootCoefficients_eq_iff ht).2
  have h : Matrix.vecMul (e6Coroot k) (CartanMatrix.E 6) = e6Root k := by
    rw [e6Root_eq_mulVec, ← Matrix.vecMul_transpose, (CartanMatrix.E_isSymm 6).eq]
  simpa +instances only [rank, numRoots, cartanMatrix_E6, simplyConnectedRootDatum_E6,
    e6SimplyConnectedRootDatum_root] using h

/-- The highest-root coefficients `(1, 2, 2, 3, 2, 1)` bound each numbered simple-root
coefficient. -/
theorem simpleRootCoefficients_E6_le (ht : E6.Valid) (k : Fin 72) (i : Fin 6) :
    E6.simpleRootCoefficients ht k i ≤ ![1, 2, 2, 3, 2, 1] i := by
  rw [simpleRootCoefficients_E6, ← e6Coroot_apply_35]
  exact e6Coroot_le_apply_35 k i

end TauCeti.DynkinType
