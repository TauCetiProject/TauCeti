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

Multilinear maps into a module `N` are acted on pointwise by every monoid acting on `N` compatibly
with the scalars of the multilinear maps. When two such actions on `N` form a scalar tower, so do
the pointwise actions on the multilinear maps. For instance, for an algebra `R` over a commutative
ring `k` and an `R`-module `M` with compatible `k`-action, the `k`-multilinear maps into `M` form a
`k`-module and an `R`-module whose `k`-action factors through `R`; this is what restriction of
scalars along `algebraMap k R` needs to recover the `k`-module of multilinear maps.

This mirrors the corresponding instance for continuous multilinear maps in Mathlib.
-/

public section

namespace MultilinearMap

variable {R₁ R₂ S T : Type*} [Semiring R₁] [Semiring R₂] {σ₁₂ : R₁ →+* R₂} {ι : Type*}
  {M₁ : ι → Type*} {N : Type*} [∀ i, AddCommMonoid (M₁ i)] [AddCommMonoid N]
  [∀ i, Module R₁ (M₁ i)] [Module R₂ N] [Monoid S] [Monoid T] [DistribMulAction S N]
  [DistribMulAction T N] [SMulCommClass R₂ S N] [SMulCommClass R₂ T N]

/-- The pointwise actions on multilinear maps form a scalar tower when the actions on the
codomain do. -/
instance [SMul S T] [IsScalarTower S T N] : IsScalarTower S T ((Π i, M₁ i) →ₘₛₗ[σ₁₂] N) :=
  FunLike.isScalarTower

end MultilinearMap
