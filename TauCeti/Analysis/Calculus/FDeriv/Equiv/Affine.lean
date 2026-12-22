/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives within sets under affine changes of variables

Let `L : E ≃L[𝕜] F` be a continuous linear equivalence and `a : F`. The affine change of variables
`q ↦ L q + a` maps a set `D` of unique differentiability to one, and the derivative within the
image of `D` of a function transported by it is the derivative of the function within `D`, composed
with `L⁻¹`. No differentiability of the function is assumed. Mathlib has the two separate cases of
continuous linear equivalences and of translations.

## Main results

* `ContinuousLinearEquiv.uniqueDiffWithinAt_image_add`,
  `ContinuousLinearEquiv.uniqueDiffOn_image_add`: images of sets of unique differentiability.
* `ContinuousLinearEquiv.fderivWithin_comp_symm_sub`: the derivative of `r ↦ f (L⁻¹ (r - a))`
  within the image of `D`.
-/

public section

open Set
open scoped Pointwise

namespace ContinuousLinearEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- An affine change of variables `q ↦ L q + a` preserves unique differentiability at a point. -/
theorem uniqueDiffWithinAt_image_add (L : E ≃L[𝕜] F) (a : F) {D : Set E} {q : E}
    (hD : UniqueDiffWithinAt 𝕜 D q) :
    UniqueDiffWithinAt 𝕜 ((fun q ↦ L q + a) '' D) (L q + a) :=
  (L.hasFDerivWithinAt.add_const a).uniqueDiffWithinAt_of_continuousLinearEquiv L hD

/-- An affine change of variables `q ↦ L q + a` preserves sets of unique differentiability. -/
theorem uniqueDiffOn_image_add (L : E ≃L[𝕜] F) (a : F) {D : Set E} (hD : UniqueDiffOn 𝕜 D) :
    UniqueDiffOn 𝕜 ((fun q ↦ L q + a) '' D) :=
  forall_mem_image.2 fun q hq ↦ L.uniqueDiffWithinAt_image_add a (hD q hq)

/-- **Affine change of variables for derivatives within sets.** The derivative of
`r ↦ f (L⁻¹ (r - a))` within the image of `D` under `q ↦ L q + a`, at `L q + a`, is the derivative
of `f` within `D` at `q` composed with `L⁻¹`. -/
theorem fderivWithin_comp_symm_sub (L : E ≃L[𝕜] F) (a : F) (f : E → G) {D : Set E} {q : E}
    (hD : UniqueDiffWithinAt 𝕜 D q) :
    fderivWithin 𝕜 (fun r ↦ f (L.symm (r - a))) ((fun q ↦ L q + a) '' D) (L q + a) =
      (fderivWithin 𝕜 f D q).comp (L.symm : F →L[𝕜] E) := by
  have himage : -a +ᵥ ((fun q ↦ L q + a) '' D) = L.symm ⁻¹' D := by
    rw [← L.image_eq_preimage_symm, ← image_vadd, image_image]
    simp
  have hu : UniqueDiffWithinAt 𝕜 (L.symm ⁻¹' D) (L q) := by
    simpa [L.image_eq_preimage_symm] using L.uniqueDiffWithinAt_image_add 0 hD
  rw [fderivWithin_comp_sub (f := fun r ↦ f (L.symm r)), himage, add_sub_cancel_right]
  simpa [Function.comp_def] using L.symm.comp_right_fderivWithin (f := f) hu

end ContinuousLinearEquiv
