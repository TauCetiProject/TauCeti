/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Group.Action.FunLike

/-!
# Scalar towers on multilinear maps

Multilinear maps into a module `N` are acted on pointwise by every type acting distributively on
`N` compatibly with the scalars of the multilinear maps. When two such actions on `N` form a
scalar tower, so do the pointwise actions on the multilinear maps. For instance, for an algebra
`R` over a commutative ring `k` and an `R`-module `M` with compatible `k`-action, the
`k`-multilinear maps into `M` form a `k`-module and an `R`-module whose `k`-action factors through
`R`; this is what restriction of scalars along `algebraMap k R` needs to recover the `k`-module of
multilinear maps.

This mirrors the corresponding instance for continuous multilinear maps in Mathlib.

`LinearMap.compMultilinearMapₗOfRestrictScalars` bundles postcomposition on `k`-multilinear
maps by an `R`-linear map as an `R`-linear map, when `R`-linear maps can be restricted to `k`.
-/

public section

namespace MultilinearMap

variable {R₁ R₂ S T : Type*} [Semiring R₁] [Semiring R₂] {σ₁₂ : R₁ →+* R₂} {ι : Type*}
  {M₁ : ι → Type*} {N : Type*} [∀ i, AddCommMonoid (M₁ i)] [AddCommMonoid N]
  [∀ i, Module R₁ (M₁ i)] [Module R₂ N] [DistribSMul S N] [DistribSMul T N]
  [SMulCommClass R₂ S N] [SMulCommClass R₂ T N]

/-- The pointwise actions on multilinear maps form a scalar tower when the actions on the
codomain do. -/
instance [SMul S T] [IsScalarTower S T N] : IsScalarTower S T ((Π i, M₁ i) →ₘₛₗ[σ₁₂] N) :=
  FunLike.isScalarTower

end MultilinearMap

namespace LinearMap

variable {k R : Type*} [Semiring k] [Semiring R] {ι : Type*} {M : ι → Type*} {N P : Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [AddCommMonoid N] [AddCommMonoid P]
  [Module k N] [Module k P] [Module R N] [Module R P] [SMulCommClass k R N]
  [SMulCommClass k R P] [CompatibleSMul N P k R]

variable (k) in
/-- Postcomposition by an `R`-linear map, acting on `k`-multilinear maps through its restriction
of scalars, is linear for the pointwise `R`-module structures. -/
def compMultilinearMapₗOfRestrictScalars (f : N →ₗ[R] P) :
    ((Π i, M i) →ₘₗ[k] N) →ₗ[R] (Π i, M i) →ₘₗ[k] P where
  toFun := (f.restrictScalars k).compMultilinearMap
  map_add' := (f.restrictScalars k).compMultilinearMap_add
  map_smul' := fun r g ↦ MultilinearMap.ext fun a ↦ f.map_smul r (g a)

/-- The bundled postcomposition applies the scalar restriction of the coefficient map. -/
@[simp]
theorem compMultilinearMapₗOfRestrictScalars_apply (f : N →ₗ[R] P) (g : (Π i, M i) →ₘₗ[k] N) :
    f.compMultilinearMapₗOfRestrictScalars k g = (f.restrictScalars k).compMultilinearMap g :=
  (rfl)

end LinearMap
