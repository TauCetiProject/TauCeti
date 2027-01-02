/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Functor
public import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.Algebra.Module.GradedModule.Dual.Precomp

/-!
# Left exactness and exactness of the restricted graded dual

The restricted dual is left exact over every commutative ring. A functional killing the
kernel descends through a surjection. For a general map, self-injectivity of the base
ring allows extension from the image to the target, giving full exactness. In both cases,
projection onto the original finite set of degrees restores finite support without changing
the pullback.

Adapted from the unpublished `RestrictedDualExact.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

open TauCeti TauCeti.GradedModuleCat CategoryTheory CategoryTheory.Limits

universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    {M N P : GradedModuleCat.{v} 𝒜}

namespace AlgHom

private theorem restrictedDualMap_hom_apply_eq_zero_iff (f : M ⟶ N)
    (α : restrictedDual e he hℬ N) :
    (restrictedDualMap e he hℬ f).hom α = 0 ↔
      (f.hom.restrictScalars k).dualMap (restrictedDualEval e he hℬ N α) = 0 := by
  rw [← (restrictedDualEval_injective e he hℬ M).eq_iff, map_zero,
    restrictedDualEval_map_eq_dualMap]

private theorem mem_range_restrictedDualMap_iff (g : N ⟶ P) (α : restrictedDual e he hℬ N) :
    α ∈ Set.range (restrictedDualMap e he hℬ g).hom ↔
      ∃ b ∈ restrictedDualCarrier P, b.comp (g.hom.restrictScalars k) =
        restrictedDualEval e he hℬ N α := by
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨_, restrictedDualEval_mem e he hℬ P β,
      (restrictedDualEval_map_eq_dualMap e he hℬ g β).symm⟩
  · rintro ⟨b, hb, heq⟩
    refine ⟨(restrictedDualRealize e he hℬ P).symm ⟨b, hb⟩,
      restrictedDualEval_injective e he hℬ N ?_⟩
    rw [restrictedDualEval_map_eq_dualMap, restrictedDualEval_realize_symm,
      LinearMap.dualMap_apply', heq]

/-- If the full linear duals form an exact pair, so do the restricted graded duals. -/
theorem restrictedDualMap_exact_of_dualMap_exact (f : M ⟶ N) (g : N ⟶ P)
    (h : Function.Exact (g.hom.restrictScalars k).dualMap (f.hom.restrictScalars k).dualMap) :
    Function.Exact (restrictedDualMap e he hℬ g).hom (restrictedDualMap e he hℬ f).hom := by
  intro α
  rw [restrictedDualMap_hom_apply_eq_zero_iff, h, mem_range_restrictedDualMap_iff]
  exact ((g.isHomogeneous.restrictScalars k).exists_mem_range_coeLinearMap_homPiece_comp_eq_iff
    (restrictedDualEval_mem e he hℬ N α)).symm

/-- Pullback along a surjection is injective on restricted forms. -/
theorem restrictedDualMap_injective_of_surjective (g : N ⟶ P) (hg : Function.Surjective g.hom) :
    Function.Injective (restrictedDualMap e he hℬ g).hom := by
  intro x y hxy
  apply restrictedDualEval_injective e he hℬ P
  apply LinearMap.dualMap_injective_of_surjective (f := g.hom.restrictScalars k) hg
  rw [← restrictedDualEval_map_eq_dualMap, ← restrictedDualEval_map_eq_dualMap, hxy]

/-- The restricted graded dual is left exact over any commutative base ring. -/
instance restrictedDualFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (restrictedDualFunctor.{u, v} e he hℬ) := by
  apply ((restrictedDualFunctor.{u, v} e he hℬ).preservesFiniteLimits_tfae.out 1 4).mp
  intro S hS
  have hg := (GradedModuleCat.epi_iff_surjective S.f.unop).mp hS.unop.epi_g
  refine ⟨exact_iff.mpr ?_, (GradedModuleCat.mono_iff_injective _).mpr
    (restrictedDualMap_injective_of_surjective e he hℬ S.f.unop hg)⟩
  apply restrictedDualMap_exact_of_dualMap_exact e he hℬ S.g.unop S.f.unop
  rw [LinearMap.dualMap_eq_lcomp, LinearMap.dualMap_eq_lcomp]
  exact LinearMap.exact_lcomp_of_exact_of_surjective k (exact_iff.mp hS.unop.exact) hg

variable [Module.Injective k k]

/-- Over a self-injective base, transposition reverses exact pairs of graded maps. -/
theorem restrictedDualMap_exact (f : M ⟶ N) (g : N ⟶ P) (h : Function.Exact f.hom g.hom) :
    Function.Exact (restrictedDualMap e he hℬ g).hom (restrictedDualMap e he hℬ f).hom := by
  have h' : Function.Exact (f.hom.restrictScalars k) (g.hom.restrictScalars k) := h
  intro α
  rw [restrictedDualMap_hom_apply_eq_zero_iff, mem_range_restrictedDualMap_iff]
  rw [LinearMap.IsHomogeneous.exists_mem_range_coeLinearMap_homPiece_comp_eq_iff_mem_and_ker_le
      (g.isHomogeneous.restrictScalars k),
    and_iff_right (restrictedDualEval_mem e he hℬ N α)]
  rw [LinearMap.dualMap_apply', h'.linearMap_ker_eq, LinearMap.range_le_ker_iff]

/-- The restricted-dual functor from the opposite category preserves finite limits and colimits. -/
theorem restrictedDualFunctor_exact :
    PreservesFiniteLimits (restrictedDualFunctor.{u, v} e he hℬ) ∧
      PreservesFiniteColimits (restrictedDualFunctor.{u, v} e he hℬ) := by
  apply ((restrictedDualFunctor.{u, v} e he hℬ).exact_tfae.out 2 4).mp
  intro S hS
  apply exact_iff.mpr
  exact restrictedDualMap_exact e he hℬ S.g.unop S.f.unop (exact_iff.mp hS.unop)

instance restrictedDualFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (restrictedDualFunctor.{u, v} e he hℬ) :=
  (restrictedDualFunctor_exact e he hℬ).2

end AlgHom
