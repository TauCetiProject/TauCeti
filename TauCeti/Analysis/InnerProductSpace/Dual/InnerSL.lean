/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Functionals given by the inner product with a vector

Let `ψ` be a continuous functional on an inner product space `E` with `ψ w = ⟪g, w⟫` for every `w`.
Then `ψ = innerSL 𝕜 g`, its norm is `‖g‖`, and, if `E` is complete, it is represented by `g`. The
same statements are given for the restriction `φ ∘ inr` of a functional `φ` on a product `F × E` to
the second factor, from the values `φ (0, w)`. For `F = ℝ` they give the norm and the representing
vector of the spatial part of a covector on the spacetime `ℝ × E`.

On a real Hilbert space the map `innerSL ℝ` is invertible, and its inverse sends a functional to the
vector representing it.

## Main results

* `InnerProductSpace.eq_innerSL_of_forall_apply_eq_inner`: `ψ = innerSL 𝕜 g`.
* `InnerProductSpace.norm_eq_of_forall_apply_eq_inner`: `‖ψ‖ = ‖g‖`.
* `InnerProductSpace.toDual_symm_eq_of_forall_apply_eq_inner`: `(toDual 𝕜 E).symm ψ = g`.
* `InnerProductSpace.comp_inr_eq_innerSL`, `InnerProductSpace.norm_comp_inr_eq`,
  `InnerProductSpace.toDual_symm_comp_inr_eq`: the case `ψ = φ ∘ inr`.
* `StrongDual.inverse_innerSL_apply`: `(innerSL ℝ).inverse q = (toDual ℝ E).symm q`.
-/

public section

namespace InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

section Functional

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {g : E}
  {ψ : StrongDual 𝕜 E}

/-- If `ψ w = ⟪g, w⟫` for every `w`, then `ψ` is the functional `innerSL 𝕜 g`. -/
theorem eq_innerSL_of_forall_apply_eq_inner (h : ∀ w, ψ w = inner 𝕜 g w) : ψ = innerSL 𝕜 g :=
  ContinuousLinearMap.ext fun w ↦ by rw [h, innerSL_apply_apply]

/-- If `ψ w = ⟪g, w⟫` for every `w`, then `ψ` has norm `‖g‖`. -/
theorem norm_eq_of_forall_apply_eq_inner (h : ∀ w, ψ w = inner 𝕜 g w) : ‖ψ‖ = ‖g‖ := by
  rw [eq_innerSL_of_forall_apply_eq_inner h, innerSL_apply_norm]

/-- If `ψ w = ⟪g, w⟫` for every `w`, then `g` is the vector representing `ψ`. -/
theorem toDual_symm_eq_of_forall_apply_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {g : E} {ψ : StrongDual 𝕜 E}
    (h : ∀ w, ψ w = inner 𝕜 g w) : (toDual 𝕜 E).symm ψ = g := by
  rw [eq_innerSL_of_forall_apply_eq_inner h, toDual_symm_innerSL]

end Functional

section Prod

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {g : E}
  [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] {φ : StrongDual 𝕜 (F × E)}

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then the restriction of `φ` to the second factor is the
functional `innerSL 𝕜 g`. -/
theorem comp_inr_eq_innerSL (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    φ.comp (ContinuousLinearMap.inr 𝕜 F E) = innerSL 𝕜 g :=
  eq_innerSL_of_forall_apply_eq_inner h

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then the restriction of `φ` to the second factor has norm
`‖g‖`. -/
theorem norm_comp_inr_eq (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    ‖φ.comp (ContinuousLinearMap.inr 𝕜 F E)‖ = ‖g‖ :=
  norm_eq_of_forall_apply_eq_inner h

/-- If `φ (0, w) = ⟪g, w⟫` for every `w`, then `g` represents the restriction of `φ` to the second
factor. -/
theorem toDual_symm_comp_inr_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {g : E} {φ : StrongDual 𝕜 (F × E)} (h : ∀ w, φ (0, w) = inner 𝕜 g w) :
    (toDual 𝕜 E).symm (φ.comp (ContinuousLinearMap.inr 𝕜 F E)) = g :=
  toDual_symm_eq_of_forall_apply_eq_inner h

end Prod

/-- On a real Hilbert space the inverse of the Riesz map `innerSL ℝ` is the inverse of
`InnerProductSpace.toDual`. -/
@[simp]
theorem _root_.StrongDual.inverse_innerSL_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (q : StrongDual ℝ E) :
    (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).inverse q = (toDual ℝ E).symm q := by
  rw [isInvertible_innerSL.inverse_apply_eq, innerSL_toDual_symm]

end InnerProductSpace
