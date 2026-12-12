/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Linear maps of products carrying the second factor into the second factor

A linear map `g : M₁ × M₂ → M₃ × M₄` that maps `0 × M₂` into `0 × M₄` is block lower triangular,
`g (x, y) = (a x, c x + d y)`. Its upper left block `a = fst ∘ g ∘ inl` is the map that `g`
induces on the quotients `(M₁ × M₂) ⧸ (0 × M₂) ≅ M₁` and `(M₃ × M₄) ⧸ (0 × M₄) ≅ M₃`. This file
records that the first coordinate of `g x` is `a x.1`, that these upper left blocks compose, and
hence that their determinants multiply.

## Main results

* `LinearMap.fst_apply_eq_fst_apply_inl_of_fst_apply_inr`: the first coordinate of `g x` is that
  of `g (x.1, 0)`.
* `LinearMap.fst_comp_comp_comp_inl_of_fst_apply_inr`: the upper left block of `g ∘ f` is the
  composition of those of `g` and `f`.
* `LinearMap.det_fst_comp_comp_comp_inl_of_fst_apply_inr`: the determinant of the upper left
  block of `g ∘ f` is the product of those of `g` and `f`.
-/

public section

namespace LinearMap

section Semiring

variable {R M₁ M₂ M₃ M₄ M₅ M₆ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄]
  [Module R M₄] [AddCommMonoid M₅] [Module R M₅] [AddCommMonoid M₆] [Module R M₆]

/-- **The first coordinate only sees the first coordinate.** If a linear map `g` of products maps
`0 × M₂` into `0 × M₄`, then the first coordinate of `g x` is that of `g (x.1, 0)`. -/
theorem fst_apply_eq_fst_apply_inl_of_fst_apply_inr (g : M₁ × M₂ →ₗ[R] M₃ × M₄)
    (hg : ∀ y, (g (0, y)).1 = 0) (x : M₁ × M₂) : (g x).1 = (g (x.1, 0)).1 := by
  conv_lhs => rw [← Prod.fst_add_snd x, map_add, Prod.fst_add, hg, add_zero]

/-- **The upper left blocks compose.** If `g` maps `0 × M₄` into `0 × M₆`, the upper left block
`fst ∘ (g ∘ f) ∘ inl` of `g ∘ f` is the composition of the upper left blocks of `g` and `f`. -/
theorem fst_comp_comp_comp_inl_of_fst_apply_inr (f : M₁ × M₂ →ₗ[R] M₃ × M₄)
    {g : M₃ × M₄ →ₗ[R] M₅ × M₆} (hg : ∀ y, (g (0, y)).1 = 0) :
    fst R M₅ M₆ ∘ₗ g ∘ₗ f ∘ₗ inl R M₁ M₂ =
      (fst R M₅ M₆ ∘ₗ g ∘ₗ inl R M₃ M₄) ∘ₗ fst R M₃ M₄ ∘ₗ f ∘ₗ inl R M₁ M₂ :=
  LinearMap.ext fun a ↦ by
    simpa using fst_apply_eq_fst_apply_inl_of_fst_apply_inr g hg (f (a, 0))

end Semiring

section CommRing

variable {R M₁ M₂ M₄ M₆ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₄] [Module R M₄] [AddCommMonoid M₆] [Module R M₆]

/-- **The determinants of the upper left blocks multiply.** If `g` maps `0 × M₄` into `0 × M₆`,
the determinant of the upper left block of `g ∘ f` is the product of those of `g` and `f`. -/
theorem det_fst_comp_comp_comp_inl_of_fst_apply_inr (f : M₁ × M₂ →ₗ[R] M₁ × M₄)
    {g : M₁ × M₄ →ₗ[R] M₁ × M₆} (hg : ∀ y, (g (0, y)).1 = 0) :
    (fst R M₁ M₆ ∘ₗ g ∘ₗ f ∘ₗ inl R M₁ M₂).det =
      (fst R M₁ M₆ ∘ₗ g ∘ₗ inl R M₁ M₄).det * (fst R M₁ M₄ ∘ₗ f ∘ₗ inl R M₁ M₂).det := by
  rw [fst_comp_comp_comp_inl_of_fst_apply_inr f hg, det_comp]

end CommRing

end LinearMap
