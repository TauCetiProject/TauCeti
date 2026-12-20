/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
/-!
# Additive maps on restrictions of scalars
-/

public section

/-- An additive map respecting scalars from the base ring induces a linear map
between the restrictions of scalars. -/
def RestrictScalars.linearMap {𝕜 K : Type*} [CommSemiring 𝕜] [Semiring K] [Algebra 𝕜 K]
    {V W : Type*} [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (f : F) (hf : ∀ (c : 𝕜) x, f (algebraMap 𝕜 K c • x) = algebraMap 𝕜 K c • f x) :
    RestrictScalars 𝕜 K V →ₗ[𝕜] RestrictScalars 𝕜 K W where
  toFun w := (RestrictScalars.addEquiv 𝕜 K W).symm (f (RestrictScalars.addEquiv 𝕜 K V w))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' c w := by
    rw [RestrictScalars.addEquiv_map_smul, hf,
      RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply]

@[simp] theorem RestrictScalars.addEquiv_linearMap
    {𝕜 K : Type*} [CommSemiring 𝕜] [Semiring K] [Algebra 𝕜 K]
    {V W : Type*} [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (f : F) (hf : ∀ (c : 𝕜) x, f (algebraMap 𝕜 K c • x) = algebraMap 𝕜 K c • f x)
    (w : RestrictScalars 𝕜 K V) :
    RestrictScalars.addEquiv 𝕜 K W (RestrictScalars.linearMap f hf w) =
      f (RestrictScalars.addEquiv 𝕜 K V w) :=
  AddEquiv.apply_symm_apply _ _

theorem RestrictScalars.linearMap_apply
    {𝕜 K : Type*} [CommSemiring 𝕜] [Semiring K] [Algebra 𝕜 K]
    {V W : Type*} [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (f : F) (hf : ∀ (c : 𝕜) x, f (algebraMap 𝕜 K c • x) = algebraMap 𝕜 K c • f x)
    (w : RestrictScalars 𝕜 K V) :
    RestrictScalars.linearMap (𝕜 := 𝕜) f hf w =
      (RestrictScalars.addEquiv 𝕜 K W).symm (f (RestrictScalars.addEquiv 𝕜 K V w)) := by
  apply (RestrictScalars.addEquiv 𝕜 K W).injective
  rw [RestrictScalars.addEquiv_linearMap, AddEquiv.apply_symm_apply]
