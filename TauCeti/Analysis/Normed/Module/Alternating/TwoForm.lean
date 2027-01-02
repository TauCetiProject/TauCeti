/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The norm bound for two-forms on pairs of vectors

The operator norm bound `ContinuousAlternatingMap.le_opNorm` for a two-form `f`, written for a pair
of vectors: `‖f ![v, w]‖ ≤ ‖f‖ * ‖v‖ * ‖w‖`
(`ContinuousAlternatingMap.norm_apply_vecCons_two_le`).
-/

public section

namespace ContinuousAlternatingMap

/-- The value of a continuous alternating two-form on a pair of vectors is at most the product of
the operator norm and the norms of the vectors. -/
theorem norm_apply_vecCons_two_le {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (f : E [⋀^Fin 2]→L[𝕜] G) (v w : E) : ‖f ![v, w]‖ ≤ ‖f‖ * ‖v‖ * ‖w‖ := by
  simpa [Fin.prod_univ_two, mul_assoc] using f.le_opNorm ![v, w]

end ContinuousAlternatingMap
