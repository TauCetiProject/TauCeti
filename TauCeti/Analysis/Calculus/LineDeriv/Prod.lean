/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Directional derivatives along the factors of a product

The directional derivative of a function on a product in a direction tangent to one of the factors
is the directional derivative of its slice (`TauCeti.lineDeriv_mk_zero`,
`TauCeti.lineDeriv_zero_mk`). When the first factor is the base field, the directional derivative in
the direction `(1, 0)` is the derivative of the slice (`TauCeti.lineDeriv_one_zero`). No
differentiability is assumed.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The directional derivative along the first factor is that of the slice. -/
theorem lineDeriv_mk_zero (f : E × F → G) (a : E) (b : F) (v : E) :
    lineDeriv 𝕜 f (a, b) (v, 0) = lineDeriv 𝕜 (fun x ↦ f (x, b)) a v := by
  simp only [lineDeriv, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

/-- The directional derivative along the second factor is that of the slice. -/
theorem lineDeriv_zero_mk (f : E × F → G) (a : E) (b : F) (w : F) :
    lineDeriv 𝕜 f (a, b) (0, w) = lineDeriv 𝕜 (fun y ↦ f (a, y)) b w := by
  simp only [lineDeriv, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

/-- The directional derivative in the direction `(1, 0)` is the derivative of the slice in the
scalar first variable. -/
theorem lineDeriv_one_zero (f : 𝕜 × F → G) (t : 𝕜) (b : F) :
    lineDeriv 𝕜 f (t, b) (1, 0) = deriv (fun s ↦ f (s, b)) t := by
  rw [lineDeriv_mk_zero, lineDeriv_one]

end TauCeti
