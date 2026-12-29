/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives within preimages under a dilation and translation

On a normed space over a nontrivially normed field `𝕜`, the affine maps `x ↦ c • x + b`, `c ≠ 0`,
preserve sets of unique differentiability under preimages, and derivatives within such preimages
scale by `c`. The derivative of the dilation `x ↦ c • x` itself, its norm and its determinant are
in `TauCeti.Analysis.Calculus.FDeriv.Smul`.

## Main declarations

* `UniqueDiffWithinAt.preimage_smul_add` and `UniqueDiffOn.preimage_smul_add`: unique
  differentiability of the preimage under `x ↦ c • x + b`, `c ≠ 0`, at a point and on a set.
* `TauCeti.fderivWithin_comp_smul_add`: the derivative of `x ↦ f (c • x + b)` within such a
  preimage is `c` times the derivative of `f`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Affine

open scoped Pointwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {c : 𝕜}

/-- If `s` has unique differentiability at `c • x + b`, `c ≠ 0`, then its preimage under
`y ↦ c • y + b` has unique differentiability at `x`. -/
theorem _root_.UniqueDiffWithinAt.preimage_smul_add {b x : E}
    (hs : UniqueDiffWithinAt 𝕜 s (c • x + b)) (hc : c ≠ 0) :
    UniqueDiffWithinAt 𝕜 ((fun y ↦ c • y + b) ⁻¹' s) x := by
  have himage : (fun y ↦ c⁻¹ • (y - b)) '' s = (fun y ↦ c • y + b) ⁻¹' s :=
    congrFun (Set.image_eq_preimage_of_inverse (g := fun y ↦ c • y + b)
      (fun y ↦ by simp [smul_smul, hc]) fun y ↦ by simp [smul_smul, hc]) s
  have h := (((hasFDerivAt_id (c • x + b)).sub_const b).const_smul c⁻¹).hasFDerivWithinAt
    |>.uniqueDiffWithinAt hs (Function.Surjective.denseRange fun y ↦ ⟨c • y, by simp [hc]⟩)
  simpa [himage, smul_smul, hc] using h

/-- The preimage of a set of unique differentiability under `x ↦ c • x + b`, `c ≠ 0`, is a set of
unique differentiability. -/
theorem _root_.UniqueDiffOn.preimage_smul_add (hs : UniqueDiffOn 𝕜 s) (hc : c ≠ 0) (b : E) :
    UniqueDiffOn 𝕜 ((fun x ↦ c • x + b) ⁻¹' s) :=
  fun _ hx ↦ (hs _ hx).preimage_smul_add hc

/-- The derivative of `x ↦ f (c • x + b)`, `c ≠ 0`, within the preimage of `s` is `c` times the
derivative of `f` within `s`. Like `fderivWithin_comp_smul`, this holds for every `f`. -/
theorem fderivWithin_comp_smul_add {f : E → F} {b x : E}
    (hs : UniqueDiffWithinAt 𝕜 s (c • x + b)) (hc : c ≠ 0) :
    fderivWithin 𝕜 (fun y ↦ f (c • y + b)) ((fun y ↦ c • y + b) ⁻¹' s) x =
      c • fderivWithin 𝕜 f s (c • x + b) := by
  have hset : b +ᵥ c • ((fun y ↦ c • y + b) ⁻¹' s) = s := by
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_smul, hc]
  rw [fderivWithin_comp_smul (f := fun y ↦ f (y + b)) c (hs.preimage_smul_add hc),
    fderivWithin_comp_add_right, hset]

end Affine

end TauCeti
