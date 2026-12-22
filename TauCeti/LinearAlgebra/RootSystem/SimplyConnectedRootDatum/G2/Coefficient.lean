/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Numbered simple-root coefficients in type G₂

The numbered simple-root coefficients of the pinned G₂ root datum agree with its explicit
twelve-root table, in the Bourbaki numbering (Bourbaki, Lie Groups and Lie Algebras,
Chapters 4--6, Plate IX).
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of G₂ are the explicit twelve-root table. -/
theorem simpleRootCoefficients_G2 (ht : G2.Valid) (k : Fin 12) :
    G2.simpleRootCoefficients ht k = g2Coeff k := by
  apply (G2.simpleRootCoefficients_eq_iff ht).2
  simp only [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
  simp +instances only [g2Coeff_apply, g2Root_apply, cartanMatrix_G2, rank, numRoots]
  decide +revert

end TauCeti.DynkinType
