/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The exterior derivative where the derivative vanishes

The exterior derivative of a differential form on a normed space alternates the derivative of the
form, so it vanishes at every point where that derivative does
(`TauCeti.extDeriv_eq_zero_of_fderiv_eq_zero`).
-/

public section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜] F} {x : E}

/-- The exterior derivative of a form vanishes at a point where the derivative of the form does. -/
theorem extDeriv_eq_zero_of_fderiv_eq_zero (h : fderiv 𝕜 ω x = 0) : extDeriv ω x = 0 := by
  rw [extDeriv, h, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

end TauCeti
