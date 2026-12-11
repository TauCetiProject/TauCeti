/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent

/-!
# Changing the coefficients of tangent vectors along linear maps

A tangent vector at the identity of `Spec A` with coefficients in an `R`-algebra `B` is a
derivation `A → B` at the counit (`Bialgebra.CounitAlgebra R A B`). Since `A` acts on `B` through
the counit, which takes values in `R`, any `R`-linear map `f : B → C` of coefficients, not only an
algebra homomorphism, carries such derivations to derivations with coefficients in `C`
(`Derivation.mapValueLinear`). This is the linear counterpart of `Derivation.mapValue`.

For instance a `ℚ`-linear form `π : ℝ → ℚ` turns a real tangent vector of a group over `ℚ` into a
rational one, and a real tangent vector of a closed subgroup into a rational tangent vector of the
same subgroup (`TauCeti.HopfIdeal.mapValueLinear_mem_lieSubalgebra`). This is how the real tangent
vectors of a group are compared with its rational Lie algebra without base change.

## Main declarations

* `TauCeti.Bialgebra.CounitAlgebra.mapLinear`: an `R`-linear map of coefficients, as a map of
  counit coefficient modules.
* `Derivation.mapValueLinear`: postcomposition of counit-valued derivations with an `R`-linear map.
* `TauCeti.HopfIdeal.mapValueLinear_mem_lieSubalgebra`: postcomposition preserves the Lie algebra
  of a closed subgroup.
-/

public section

namespace TauCeti.Bialgebra.CounitAlgebra

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [_root_.Bialgebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- An `R`-linear map of coefficient algebras, regarded as a linear map for the `A`-module
structures induced by the counit. -/
noncomputable def mapLinear (f : B →ₗ[R] C) :
    CounitAlgebra R A B →ₗ[A] CounitAlgebra R A C where
  toFun b := (algEquivSelf R A C).symm (f (algEquivSelf R A B b))
  map_add' b b' := by rw [map_add, map_add, map_add]
  map_smul' a b := by
    apply (algEquivSelf R A C).injective
    simp only [RingHom.id_apply, algEquivSelf_smul, AlgEquiv.apply_symm_apply]
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- The coefficient map `mapLinear f` is `f` after identifying the counit coefficient modules
with the coefficient algebras.

This is not a `simp` lemma: `CounitAlgebra.algEquivSelf_apply` already rewrites its left-hand
side, and `mapLinear_apply` is the `simp` form. -/
theorem algEquivSelf_mapLinear (f : B →ₗ[R] C) (b : CounitAlgebra R A B) :
    algEquivSelf R A C (mapLinear (A := A) f b) = f (algEquivSelf R A B b) :=
  (algEquivSelf R A C).apply_symm_apply _

/-- The coefficient map `mapLinear f` acts by `f` on the underlying coefficients. -/
@[simp]
theorem mapLinear_apply (f : B →ₗ[R] C) (b : CounitAlgebra R A B) :
    mapLinear (A := A) f b = f b := by
  -- `mapLinear` has no generated application lemma; unfolding its `toFun` field exposes `f`
  -- between the two identifications `algEquivSelf`, which act as the identity.
  change (algEquivSelf R A C).symm (f (algEquivSelf R A B b)) = f b
  rw [algEquivSelf_apply, algEquivSelf_symm_apply]

end TauCeti.Bialgebra.CounitAlgebra

namespace Derivation

open TauCeti

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [_root_.Bialgebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Postcomposition of a counit-valued derivation with an `R`-linear map of coefficients. Unlike
`Derivation.mapValue`, the map of coefficients need not be multiplicative, because the
coordinate algebra acts on the coefficients through the counit. -/
noncomputable def mapValueLinear (f : B →ₗ[R] C) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) →ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A C) :=
  ((Bialgebra.CounitAlgebra.mapLinear (A := A) f).compDer (R := R)).restrictScalars R

/-- Postcomposition with a linear map of coefficients acts pointwise. -/
@[simp]
theorem mapValueLinear_apply (f : B →ₗ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    mapValueLinear f d a = f (d a) := by
  rw [mapValueLinear, LinearMap.coe_restrictScalars, coe_comp, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, coeFn_coe, Bialgebra.CounitAlgebra.mapLinear_apply]

/-- Postcomposition with a linear map of coefficients acts pointwise, after identifying the counit
coefficient modules with the coefficient algebras.

This is not a `simp` lemma: `CounitAlgebra.algEquivSelf_apply` already rewrites its left-hand
side. -/
theorem algEquivSelf_mapValueLinear_apply (f : B →ₗ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A C (mapValueLinear f d a) =
      f (Bialgebra.CounitAlgebra.algEquivSelf R A B (d a)) := by
  rw [mapValueLinear, LinearMap.coe_restrictScalars, coe_comp, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, coeFn_coe]
  exact Bialgebra.CounitAlgebra.algEquivSelf_mapLinear f (d a)

end Derivation

namespace TauCeti.HopfIdeal

variable {R H B C : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C]

/-- Changing coefficients along a linear map preserves the tangent Lie algebra of a closed
subgroup. -/
theorem mapValueLinear_mem_lieSubalgebra (I : HopfIdeal R H) (f : B →ₗ[R] C)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.mapValueLinear f d ∈ I.lieSubalgebra (B := C) := by
  rw [mem_lieSubalgebra_iff] at hd ⊢
  intro x hx
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective
  rw [Derivation.algEquivSelf_mapValueLinear_apply, hd x hx, map_zero, map_zero, map_zero]

end TauCeti.HopfIdeal
