/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The restriction of a functional on a product to a Hilbert space factor

Let `φ` be a continuous functional on `F × E`, with `E` an inner product space, whose restriction to
the second factor is `w ↦ ⟪g, w⟫`. The restriction has norm `‖g‖`, and, if `E` is complete, it is
represented by `g`. For `F = ℝ` these are the norm and the representing vector of the spatial part
of a covector on the spacetime `ℝ × E`.

## Main results

* `InnerProductSpace.norm_comp_inr_eq`: `‖φ ∘ inr‖ = ‖g‖`.
* `InnerProductSpace.toDual_symm_comp_inr_eq`: `(toDual 𝕜 E).symm (φ ∘ inr) = g`.
-/

public section

namespace InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {φ : StrongDual 𝕜 (F × E)} {g : E}

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then the restriction of `φ` to the second factor is the
functional `⟪g, ·⟫`. -/
private theorem comp_inr_eq_innerSL (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    φ.comp (ContinuousLinearMap.inr 𝕜 F E) = innerSL 𝕜 g :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h, innerSL_apply_apply]

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then the restriction of `φ` to the second factor has norm
`‖g‖`. -/
theorem norm_comp_inr_eq (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    ‖φ.comp (ContinuousLinearMap.inr 𝕜 F E)‖ = ‖g‖ := by
  rw [comp_inr_eq_innerSL h, innerSL_apply_norm]

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then `g` represents the restriction of `φ` to the second
factor. -/
theorem toDual_symm_comp_inr_eq [CompleteSpace E] (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    (toDual 𝕜 E).symm (φ.comp (ContinuousLinearMap.inr 𝕜 F E)) = g := by
  refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [toDual_symm_apply, comp_inr_eq_innerSL h, innerSL_apply_apply]

end InnerProductSpace
