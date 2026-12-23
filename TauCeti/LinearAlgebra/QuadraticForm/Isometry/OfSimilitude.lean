/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Similitudes as isometries from the scaled quadratic map

Let `Q₁` and `Q₂` be quadratic maps on `M₁` and `M₂` with the same codomain. A similitude from `Q₁`
to `Q₂` with multiplier `c` is a linear equivalence `g : M₁ ≃ M₂` with `Q₂ (g v) = c • Q₁ v`. It is
the same thing as an isometric equivalence from `c • Q₁` to `Q₂`, so constructions which are
functorial in isometries apply to similitudes. The multiplier need not be a unit.

## Main definitions

* `QuadraticMap.IsometryEquiv.ofSimilitude`: a similitude from `Q₁` to `Q₂` with multiplier `c`, as
  an isometric equivalence from `c • Q₁` to `Q₂`.
-/

public section

namespace QuadraticMap.IsometryEquiv

variable {R S M₁ M₂ N : Type*} [CommSemiring R] [Monoid S] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] [DistribMulAction S N]
  [SMulCommClass S R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

/-- **A similitude is an isometry from the scaled quadratic map**: a linear equivalence `g` with
`Q₂ (g v) = c • Q₁ v` is an isometric equivalence from `c • Q₁` to `Q₂`. -/
def ofSimilitude (g : M₁ ≃ₗ[R] M₂) (c : S) (h : ∀ v, Q₂ (g v) = c • Q₁ v) :
    (c • Q₁).IsometryEquiv Q₂ where
  toLinearEquiv := g
  map_app' := h

/-- The isometric equivalence attached to a similitude `g` is `g` on vectors. -/
@[simp]
theorem ofSimilitude_apply (g : M₁ ≃ₗ[R] M₂) (c : S) (h : ∀ v, Q₂ (g v) = c • Q₁ v) (v : M₁) :
    ofSimilitude g c h v = g v :=
  (rfl)

/-- The inverse of the isometric equivalence attached to a similitude `g` is `g.symm` on
vectors. -/
@[simp]
theorem ofSimilitude_symm_apply (g : M₁ ≃ₗ[R] M₂) (c : S) (h : ∀ v, Q₂ (g v) = c • Q₁ v)
    (v : M₂) : (ofSimilitude g c h).symm v = g.symm v :=
  (rfl)

end QuadraticMap.IsometryEquiv
