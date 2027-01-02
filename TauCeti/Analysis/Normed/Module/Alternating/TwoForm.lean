/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Two-forms on pairs of vectors

The operator norm bound `ContinuousAlternatingMap.le_opNorm` for a two-form `f`, written for a pair
of vectors: `‖f ![v, w]‖ ≤ ‖f‖ * ‖v‖ * ‖w‖`
(`ContinuousAlternatingMap.norm_apply_vecCons_two_le`), and the continuity of the value of a
continuous family of two-forms on two continuous vector fields
(`ContinuousOn.continuousAlternatingMap_apply_vecCons_two`).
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

/-- The value of a continuous family of two-forms on two continuous vector fields is
continuous. -/
theorem ContinuousOn.continuousAlternatingMap_apply_vecCons_two {𝕜 E G X : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace X] {S : Set X}
    {f : X → E [⋀^Fin 2]→L[𝕜] G} {v w : X → E} (hf : ContinuousOn f S) (hv : ContinuousOn v S)
    (hw : ContinuousOn w S) : ContinuousOn (fun x ↦ f x ![v x, w x]) S :=
  hf.eval (hv.matrixVecCons (hw.matrixVecCons continuousOn_const))
