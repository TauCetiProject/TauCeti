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
The comparison specializes the uniform simply-laced coefficient identity.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₇ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E7 (ht : E7.Valid) (k : Fin 126) :
    E7.simpleRootCoefficients ht k = e7Coroot k := by
  simpa +instances only [rank, numRoots, simplyConnectedRootDatum_E7,
    e7SimplyConnectedRootDatum_coroot] using
    E7.simpleRootCoefficients_eq_coroot ht isSimplyLaced_E7 k

/-- The highest-root coefficients bound each numbered simple-root coefficient. -/
theorem simpleRootCoefficients_E7_le (ht : E7.Valid) (k : Fin 126) (i : Fin 7) :
    E7.simpleRootCoefficients ht k i ≤ ![2, 2, 3, 4, 3, 2, 1] i := by
  rw [simpleRootCoefficients_E7]
  simpa only [e7Coroot_apply_62] using e7Coroot_le_apply_62 k i

end TauCeti.DynkinType
