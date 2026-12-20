/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Changing the first variable of a function on a product

For a map `g : H → E` and a function `f : E × F → G`, the function `w ↦ f (g w.1, w.2)` is
`f ∘ Prod.map g id`. This file records its derivative and its derivatives along the two factors:
along the second factor it is the derivative of `f` there, and along the first factor it is the
derivative of `f` there composed with that of `g`. For instance, if `f` is a family of maps
depending on a parameter in `F`, these are the derivatives of the family `f (g ·, s)` in the
parameter and in the point.

## Main declarations

* `TauCeti.hasFDerivAt_comp_prodMap`: the chain rule for `w ↦ f (g w.1, w.2)`.
* `TauCeti.fderiv_comp_prodMap_comp_inr`, `TauCeti.fderiv_comp_prodMap_comp_inl`: its derivatives
  along the second and the first factor.
-/

public section

namespace TauCeti

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] {f : E × F → G} {g : H → E} {z : H × F}

/-- **The chain rule for a change of the first variable.** If `g` is differentiable at `z.1` and
`f` at `(g z.1, z.2)`, then `w ↦ f (g w.1, w.2)`, which is `f ∘ Prod.map g id`, has at `z` the
derivative of `f` composed with `Dg(z.1) × id`. -/
theorem hasFDerivAt_comp_prodMap (hg : DifferentiableAt 𝕜 g z.1)
    (hf : DifferentiableAt 𝕜 f (g z.1, z.2)) :
    HasFDerivAt (fun w : H × F ↦ f (g w.1, w.2))
      ((fderiv 𝕜 f (g z.1, z.2)).comp
        ((fderiv 𝕜 g z.1).prodMap (ContinuousLinearMap.id 𝕜 F))) z :=
  hf.hasFDerivAt.comp z (hg.hasFDerivAt.prodMap z (hasFDerivAt_id _))

/-- The derivative of `w ↦ f (g w.1, w.2)` along the second factor is that of `f`: changing the
first variable by `g` does not affect it. -/
theorem fderiv_comp_prodMap_comp_inr (hg : DifferentiableAt 𝕜 g z.1)
    (hf : DifferentiableAt 𝕜 f (g z.1, z.2)) :
    (fderiv 𝕜 (fun w : H × F ↦ f (g w.1, w.2)) z).comp (ContinuousLinearMap.inr 𝕜 H F) =
      (fderiv 𝕜 f (g z.1, z.2)).comp (ContinuousLinearMap.inr 𝕜 E F) := by
  rw [(hasFDerivAt_comp_prodMap hg hf).fderiv]
  ext w
  simp

/-- The derivative of `w ↦ f (g w.1, w.2)` along the first factor is that of `f` along the first
factor, composed with the derivative of `g`. -/
theorem fderiv_comp_prodMap_comp_inl (hg : DifferentiableAt 𝕜 g z.1)
    (hf : DifferentiableAt 𝕜 f (g z.1, z.2)) :
    (fderiv 𝕜 (fun w : H × F ↦ f (g w.1, w.2)) z).comp (ContinuousLinearMap.inl 𝕜 H F) =
      ((fderiv 𝕜 f (g z.1, z.2)).comp (ContinuousLinearMap.inl 𝕜 E F)).comp (fderiv 𝕜 g z.1) := by
  rw [(hasFDerivAt_comp_prodMap hg hf).fderiv]
  ext w
  simp

end TauCeti
