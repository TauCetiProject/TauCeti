/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivative along an affine line
-/

public section

namespace TauCeti

/-- An affine line through `v` with direction `w` has derivative `w` at every parameter. -/
theorem hasDerivAt_add_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (v w : E) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ v + s • w) w t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add v

end TauCeti
