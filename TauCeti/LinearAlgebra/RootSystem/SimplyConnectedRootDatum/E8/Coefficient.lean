/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot

/-!
# Numbered simple-root coefficients in type E₈

Since E₈ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e8Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VII.
The comparison specializes the uniform simply-laced coefficient identity.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₈ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E8 (ht : E8.Valid) (k : Fin 240) :
    E8.simpleRootCoefficients ht k = e8Coroot k := by
  simpa +instances only [rank, numRoots, simplyConnectedRootDatum_E8,
    e8SimplyConnectedRootDatum_coroot] using
    E8.simpleRootCoefficients_eq_coroot ht isSimplyLaced_E8 k

/-- The highest-root coefficients bound each numbered simple-root coefficient. -/
theorem simpleRootCoefficients_E8_le (ht : E8.Valid) (k : Fin 240) (i : Fin 8) :
    E8.simpleRootCoefficients ht k i ≤ ![2, 3, 4, 6, 5, 4, 3, 2] i := by
  rw [simpleRootCoefficients_E8]
  simpa only [e8Coroot_apply_last_positive] using e8Coroot_le_apply_119 k i

end TauCeti.DynkinType
