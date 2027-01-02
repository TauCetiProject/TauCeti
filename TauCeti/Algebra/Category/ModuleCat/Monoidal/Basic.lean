/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Evaluating morphisms of the closed monoidal structure on modules

A linear map out of a tensor product `M ⊗[R] N`, viewed through `ModuleCat.ofHom` as a morphism
out of the monoidal tensor `ModuleCat.of R M ⊗ ModuleCat.of R N`, evaluates as the original map,
and so the morphism induced by a bilinear map sends a pure tensor `a ⊗ₜ b` to its value at `a` and
`b`; likewise a linear map out of `R`, viewed as a morphism out of the tensor unit, evaluates at any
scalar as the original map. Restriction of internal Homs along a map `f` sends `g` to `f ≫ g`.
These record the carrier identifications so that callers can rewrite instead of restating goals.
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

/-- The morphism out of the tensor product induced by a bilinear map `f` sends `a ⊗ₜ b` to
`f a b`. -/
theorem ofHom_lift_hom_tmul {A B C : ModuleCat.{u} R} (f : A →ₗ[R] B →ₗ[R] C) (a : A) (b : B) :
    ModuleCat.Hom.hom (A := A ⊗ B) (B := C) (ModuleCat.ofHom (TensorProduct.lift f)) (a ⊗ₜ b) =
      f a b :=
  TensorProduct.lift.tmul (R := R) (R₂ := R) (f' := f) a b

/-- `ModuleCat.ofHom` of a map out of `R`, as a morphism out of the tensor unit, evaluates
as that map. -/
theorem ofHom_apply_tensorUnit {M : Type u} [AddCommGroup M] [Module R M] (φ : R →ₗ[R] M) (r : R) :
    (ModuleCat.ofHom φ : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R M) r = φ r :=
  rfl

end ModuleCat.MonoidalCategory

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- For modules, `MonoidalClosed.pre f` is precomposition with `f`. Like Mathlib's
`ModuleCat.ihom_map_apply`, this holds by definition of the closed structure on modules. -/
@[simp]
theorem monoidalClosed_pre_app_apply {M N : ModuleCat.{u} R} (P : ModuleCat.{u} R) (f : N ⟶ M)
    (g : (ihom M).obj P) : (MonoidalClosed.pre f).app P g = f ≫ g :=
  rfl

end ModuleCat
