/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Intertwining invertible continuous linear maps
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Intertwining invertible operators also intertwines their inverses. -/
theorem comp_units_inv_eq_of_comp_eq {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {u : (U →L[𝕜] U)ˣ} {v : (V →L[𝕜] V)ˣ}
    {H H' : U →L[𝕜] V} (h : H'.comp u.val = v.val.comp H) :
    H.comp u⁻¹.val = v⁻¹.val.comp H' := by
  have hu : u.val.comp u⁻¹.val = ContinuousLinearMap.id 𝕜 _ := Units.mul_inv u
  have hv : v⁻¹.val.comp v.val = ContinuousLinearMap.id 𝕜 _ := Units.inv_mul v
  rw [← ContinuousLinearMap.id_comp (H.comp _), ← hv, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc v.val, ← h, ContinuousLinearMap.comp_assoc, hu,
    ContinuousLinearMap.comp_id]

end ContinuousLinearMap
