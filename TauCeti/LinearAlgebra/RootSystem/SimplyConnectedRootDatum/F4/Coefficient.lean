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

The coefficient bridge follows the G₂ formalization `simpleRootCoefficients_G2`.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of F₄ are the positive-root table on the first
twenty-four indices and its negative on the remaining indices. -/
theorem simpleRootCoefficients_F4 (ht : F4.Valid) (k : Fin 48) :
    F4.simpleRootCoefficients ht k =
      f4SignedCoefficients f4RootCoefficients k := by
  apply (F4.simpleRootCoefficients_eq_iff ht).2
  calc
    _ = ∑ i, f4SignedCoefficients f4RootCoefficients k i •
        (F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) :=
      (F4.sum_smul_root_simpleIndex ht _).symm
    _ = _ := by
      simpa +instances only [simpleIndex_F4, simplyConnectedRootDatum_F4,
        f4SimplyConnectedRootDatum_root, rank, numRoots]
        using (f4Root_eq_signed_sum k).symm

end TauCeti.DynkinType
