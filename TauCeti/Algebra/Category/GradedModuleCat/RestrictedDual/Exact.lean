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
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Algebra.DirectSum.Supported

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

namespace TauCeti.GradedModuleCat

/-- A restricted functional factors through a graded map by a restricted functional
exactly when it factors through the underlying linear map. -/
theorem exists_restrictedDual_comp_eq_iff (g : N ⟶ P) {a : Module.Dual k N}
    (ha : a ∈ restrictedDualCarrier N) :
    (∃ b ∈ restrictedDualCarrier P, b.comp (g.hom.restrictScalars k) = a) ↔
      ∃ b : Module.Dual k P, b.comp (g.hom.restrictScalars k) = a := by
  refine ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨s, hs⟩ := (N.grading.mem_range_coeLinearMap_homPiece_iff k a).mp ha
  let π := DirectSum.supportedProj P.grading.piece (s : Set ℤ)
  refine ⟨b.comp π, (P.grading.mem_range_coeLinearMap_homPiece_iff k _).mpr ⟨s, ?_⟩, ?_⟩
  · intro j x hx hj
    have hπ : π x = 0 := DirectSum.supportedProj_of_notMem hx hj
    rw [LinearMap.comp_apply, hπ, map_zero]
  · apply N.grading.linearMap_ext
    intro j x hx
    by_cases hj : j ∈ s
    · have hπ : π (g.hom x) = g.hom x := DirectSum.supportedProj_of_mem (map_mem g hx) hj
      exact (congrArg b hπ).trans (LinearMap.congr_fun hb x)
    · have hπ : π (g.hom x) = 0 := DirectSum.supportedProj_of_notMem (map_mem g hx) hj
      exact (congrArg b hπ).trans (b.map_zero.trans (hs j x hx hj).symm)

/-- Over a self-injective base, a restricted functional vanishing on the kernel of a
graded map factors through it by another restricted functional. -/
theorem exists_restrictedDual_comp_eq [Module.Injective k k] (g : N ⟶ P) {a : Module.Dual k N}
    (ha : a ∈ restrictedDualCarrier N) (hz : ∀ x, g.hom x = 0 → a x = 0) :
    ∃ b ∈ restrictedDualCarrier P, b.comp (g.hom.restrictScalars k) = a :=
  (exists_restrictedDual_comp_eq_iff g ha).mpr <|
    (LinearMap.exists_comp_eq_iff_ker_le _ _).mpr fun x hx ↦ hz x hx

end TauCeti.GradedModuleCat

namespace AlgHom

/-- If the full linear duals form an exact pair, so do the restricted graded duals. -/
theorem restrictedDualMap_exact_of_dualMap_exact (f : M ⟶ N) (g : N ⟶ P)
    (h : Function.Exact (g.hom.restrictScalars k).dualMap (f.hom.restrictScalars k).dualMap) :
    Function.Exact (restrictedDualMap e he hℬ g).hom (restrictedDualMap e he hℬ f).hom := by
  intro α
  rw [← (restrictedDualEval_injective e he hℬ M).eq_iff, map_zero,
    restrictedDualEval_map_eq_dualMap, h]
  constructor
  · rintro ⟨b, hb⟩
    rw [LinearMap.dualMap_apply'] at hb
    obtain ⟨b', hb', heq⟩ :=
      (exists_restrictedDual_comp_eq_iff g (restrictedDualEval_mem e he hℬ N α)).mpr ⟨b, hb⟩
    refine ⟨(restrictedDualRealize e he hℬ P).symm ⟨b', hb'⟩,
      restrictedDualEval_injective e he hℬ N ?_⟩
    rw [restrictedDualEval_map_eq_dualMap, restrictedDualEval_realize_symm,
      LinearMap.dualMap_apply', heq]
  · rintro ⟨β, rfl⟩
    exact ⟨restrictedDualEval e he hℬ P β, (restrictedDualEval_map_eq_dualMap e he hℬ g β).symm⟩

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
  apply restrictedDualMap_exact_of_dualMap_exact
  -- Restricting scalars leaves the two underlying functions unchanged.
  have h' : Function.Exact (f.hom.restrictScalars k) (g.hom.restrictScalars k) := h
  intro a
  simp only [Set.mem_range, LinearMap.dualMap_apply', LinearMap.exists_comp_eq_iff_ker_le,
    h'.linearMap_ker_eq, LinearMap.range_le_ker_iff]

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
