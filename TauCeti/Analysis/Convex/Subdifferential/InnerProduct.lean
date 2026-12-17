/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Subgradients for the inner product and for the evaluation pairing

On a real inner product space `E` a function `f : E → EReal` has two natural subdifferentials:
`subdifferential (innerₗ E) f x ⊆ E`, for the inner product, and
`subdifferential (topDualPairing ℝ E).flip f x ⊆ StrongDual ℝ E`, for the evaluation pairing of `E`
with its continuous dual. A vector `y` is a subgradient for the first exactly when the functional
`innerSL ℝ y = ⟪y, ·⟫` is one for the second, and on a Hilbert space, where every continuous linear
functional is of this form, the second subdifferential is the image of the first under
`InnerProductSpace.toDual`.

## Main results

* `TauCeti.mem_subdifferential_innerₗ_iff`: `y` is a subgradient for the inner product exactly when
  `innerSL ℝ y` is a subgradient for the evaluation pairing.
* `TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual`: on a real Hilbert space the
  continuous linear subgradients are the images under `InnerProductSpace.toDual` of the subgradients
  for the inner product.
-/

public section

namespace TauCeti

open InnerProductSpace RealInnerProductSpace

/-- A vector `y` is a subgradient of `f` at `x` for the inner product exactly when the functional
`innerSL ℝ y = ⟪y, ·⟫` is a subgradient of `f` at `x` for the evaluation pairing. -/
theorem mem_subdifferential_innerₗ_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x y : E} :
    y ∈ subdifferential (innerₗ E) f x ↔
      innerSL ℝ y ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  simp [real_inner_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal} {x : E}

/-- On a real Hilbert space the continuous linear subgradients of `f` at `x` are the images under
`InnerProductSpace.toDual` of its subgradients for the inner product. -/
theorem subdifferential_topDualPairing_flip_eq_image_toDual [CompleteSpace E] :
    subdifferential (topDualPairing ℝ E).flip f x =
      toDual ℝ E '' subdifferential (innerₗ E) f x := by
  ext u
  rw [← (toDual ℝ E).apply_symm_apply u, (toDual ℝ E).injective.mem_set_image]
  exact mem_subdifferential_innerₗ_iff.symm

end TauCeti
