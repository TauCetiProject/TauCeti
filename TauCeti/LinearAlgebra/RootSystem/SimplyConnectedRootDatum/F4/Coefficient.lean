/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Numbered simple-root coefficients in type F₄

The numbered simple-root coefficients of the pinned F₄ root datum agree with its explicit
positive-root table and its negative. The positive roots are ordered as in `f4RootCoefficients`;
the simple-root numbering follows Bourbaki, Lie Groups and Lie Algebras, Chapters 4--6, Plate VIII.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of F₄ are the positive-root table on the first
twenty-four indices and its negative on the remaining indices. -/
theorem simpleRootCoefficients_F4 (ht : F4.Valid) (k : Fin 48) :
    F4.simpleRootCoefficients ht k =
      f4SignedCoefficients f4RootCoefficients k := by
  apply (F4.simpleRootCoefficients_eq_iff ht).2
  simp only [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_root]
  simp +instances only [f4SignedCoefficients_apply, f4RootCoefficients_apply, f4Root,
    cartanMatrix_F4, rank, numRoots]
  decide +revert

end TauCeti.DynkinType
