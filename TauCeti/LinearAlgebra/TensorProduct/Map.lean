/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Composites of tensor products of semilinear maps

Mathlib's `TensorProduct.map_map` composes `TensorProduct.map f₁ g₁` with `TensorProduct.map f₂ g₂`
when the three scalar maps form a `RingHomCompTriple`. This file gives the pointwise form for any
third pair `f₃`, `g₃` that agrees with the composites, without such an instance. It serves maps
over scalar automorphisms, whose composite scalar maps are equal to the third one only pointwise.

## Main declarations

* `TensorProduct.map_map_eq_map`: if `f₂ (f₁ x) = f₃ x` and `g₂ (g₁ y) = g₃ y` for all `x` and
  `y`, then `map f₂ g₂ (map f₁ g₁ z) = map f₃ g₃ z`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R₁ R₂ R₃ : Type*} [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃]
  {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃}
  {M₁ N₁ M₂ N₂ M₃ N₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid N₁] [AddCommMonoid M₂]
  [AddCommMonoid N₂] [AddCommMonoid M₃] [AddCommMonoid N₃] [Module R₁ M₁] [Module R₁ N₁]
  [Module R₂ M₂] [Module R₂ N₂] [Module R₃ M₃] [Module R₃ N₃]

/-- If `f₂ (f₁ x) = f₃ x` for all `x` and `g₂ (g₁ y) = g₃ y` for all `y`, then
`map f₂ g₂ (map f₁ g₁ z) = map f₃ g₃ z` for every `z`. -/
theorem map_map_eq_map {f₁ : M₁ →ₛₗ[σ₁₂] M₂} {g₁ : N₁ →ₛₗ[σ₁₂] N₂} {f₂ : M₂ →ₛₗ[σ₂₃] M₃}
    {g₂ : N₂ →ₛₗ[σ₂₃] N₃} {f₃ : M₁ →ₛₗ[σ₁₃] M₃} {g₃ : N₁ →ₛₗ[σ₁₃] N₃}
    (hf : ∀ x, f₂ (f₁ x) = f₃ x) (hg : ∀ y, g₂ (g₁ y) = g₃ y) (z : M₁ ⊗[R₁] N₁) :
    map f₂ g₂ (map f₁ g₁ z) = map f₃ g₃ z := by
  induction z with
  | tmul x y => simp only [map_tmul, hf, hg]
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorProduct
