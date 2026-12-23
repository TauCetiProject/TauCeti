/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Evaluating `ModuleCat.ofHom` on tensor products and the tensor unit

A linear map out of a tensor product `M ⊗[R] N`, viewed through `ModuleCat.ofHom` as a morphism
out of the monoidal tensor `ModuleCat.of R M ⊗ ModuleCat.of R N`, evaluates as the original map;
likewise a linear map out of `R`, viewed as a morphism out of the tensor unit, evaluates at any
scalar as the original map. These record the carrier identifications so that callers can rewrite
instead of restating goals.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace ModuleCat.MonoidalCategory

variable {R : Type u} [CommRing R]

/-- `ModuleCat.ofHom` of a map out of a tensor product evaluates as that map. -/
theorem ofHom_apply_tensor {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (φ : M ⊗[R] N →ₗ[R] P) (x : M ⊗[R] N) :
    (ModuleCat.ofHom φ : ModuleCat.of R M ⊗ ModuleCat.of R N ⟶ ModuleCat.of R P) x = φ x :=
  rfl

/-- `ModuleCat.ofHom` of a map out of `R`, as a morphism out of the tensor unit, evaluates
as that map. -/
theorem ofHom_apply_tensorUnit {M : Type u} [AddCommGroup M] [Module R M] (φ : R →ₗ[R] M) (r : R) :
    (ModuleCat.ofHom φ : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R M) r = φ r :=
  rfl

end ModuleCat.MonoidalCategory
