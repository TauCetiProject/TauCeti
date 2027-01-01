/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Functor
public import Mathlib.Algebra.Module.Injective
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Algebra.DirectSum.Supported

/-!
# Exactness of the restricted graded dual over a self-injective ring

A functional killing the kernel descends to the image and extends over the target
when the ground ring is self-injective. Projection onto the original finite set of
degrees restores finite support without changing the pullback.

Adapted from the unpublished `RestrictedDualExact.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Limits MulOpposite

universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    {M N P : GradedModuleCat.{v} 𝒜}

variable [Module.Injective k k]

/-- A restricted functional vanishing on the kernel of a graded map factors through it
by another restricted functional. -/
theorem exists_restrictedDual_comp_eq (g : N ⟶ P) {a : Module.Dual k N}
    (ha : a ∈ restrictedDualCarrier N) (hz : ∀ x, g.hom x = 0 → a x = 0) :
    ∃ b ∈ restrictedDualCarrier P, b.comp (g.hom.restrictScalars k) = a := by
  obtain ⟨b, hb⟩ := (LinearMap.exists_comp_eq_iff_ker_le (g.hom.restrictScalars k) a).mpr
    (fun x hx ↦ hz x hx)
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

/-- Transposition reverses exact pairs of graded maps, with arbitrary graded pieces. -/
theorem restrictedDualMap_exact (f : M ⟶ N) (g : N ⟶ P) (h : Function.Exact f.hom g.hom) :
    Function.Exact (restrictedDualMap e he g).hom (restrictedDualMap e he f).hom := by
  intro α
  constructor
  · intro hα
    obtain ⟨b, hb, heq⟩ := exists_restrictedDual_comp_eq g (restrictedDualEval_mem e he N α) (by
      intro x hx
      obtain ⟨m, rfl⟩ := (h x).mp hx
      rw [← restrictedDualEval_map e he f, hα, map_zero, LinearMap.zero_apply])
    refine ⟨restrictedDualLift e he b hb, restrictedDualEval_injective e he N ?_⟩
    ext x
    rw [restrictedDualEval_map, restrictedDualEval_lift]
    exact LinearMap.congr_fun heq x
  · rintro ⟨β, rfl⟩
    apply restrictedDualEval_injective e he M
    ext m
    rw [restrictedDualEval_map, restrictedDualEval_map, h.apply_apply_eq_zero m,
      map_zero, map_zero, LinearMap.zero_apply]

/-- The restricted-dual functor from the opposite category preserves finite limits and colimits. -/
theorem restrictedDualFunctor_exact :
    PreservesFiniteLimits (restrictedDualFunctor.{u, v} e he) ∧
      PreservesFiniteColimits (restrictedDualFunctor.{u, v} e he) := by
  apply ((restrictedDualFunctor.{u, v} e he).exact_tfae.out 2 4).mp
  intro S hS
  apply exact_iff.mpr
  exact restrictedDualMap_exact e he S.g.unop S.f.unop (exact_iff.mp hS.unop)

instance restrictedDualFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (restrictedDualFunctor.{u, v} e he) :=
  (restrictedDualFunctor_exact e he).1

instance restrictedDualFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (restrictedDualFunctor.{u, v} e he) :=
  (restrictedDualFunctor_exact e he).2

end TauCeti.GradedModuleCat
