/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Finite free factorization into a projective module

A map from a finite module into a projective module has image fixed by an endomorphism
factoring through a finite free module. This follows by bounding the supports of the
images of a finite generating set in a free module of which the target is a retract.
-/

public section

namespace LinearMap

universe u v

/-- A map into a projective module from a finite module factors through a finite free module.
The first leg is the composite of the original map and a map defined on its whole target. -/
theorem exists_finite_free_comp_eq {R : Type u} {M : Type*} {P : Type v}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [Module.Finite R M] [Module.Projective R P] (g : M →ₗ[R] P) :
    ∃ (ι : Type v) (_ : Fintype ι) (b : P →ₗ[R] (ι →₀ R))
      (a : (ι →₀ R) →ₗ[R] P), (a ∘ₗ b) ∘ₗ g = g := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := P)).mp inferInstance
  obtain ⟨π, hπ⟩ : ∃ π : (P →₀ R) →ₗ[R] P, π ∘ₗ s = .id := ⟨_, hs⟩
  obtain ⟨S, hS⟩ := (s ∘ₗ g).exists_finset_support_subset
  have hrange : ∀ x, s (g x) ∈ Finsupp.supported R R (S : Set P) := fun x ↦
    (Finsupp.mem_supported R _).mpr (hS x)
  let L := Finsupp.supported R R (S : Set P)
  let e := Finsupp.supportedEquivFinsupp (M := R) (R := R) (S : Set P)
  let a : (S →₀ R) →ₗ[R] P := π ∘ₗ L.subtype ∘ₗ e.symm.toLinearMap
  let b : P →ₗ[R] (S →₀ R) := e.toLinearMap ∘ₗ Finsupp.restrictDom R R (S : Set P) ∘ₗ s
  refine ⟨S, inferInstance, b, a, LinearMap.ext ?_⟩
  intro x
  have h : (Finsupp.restrictDom R R (S : Set P) (s (g x)) : P →₀ R) = s (g x) :=
    congrArg Subtype.val (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (S : Set P))
      ⟨s (g x), hrange x⟩)
  simp only [LinearMap.comp_apply, a, b, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply, h]
  exact LinearMap.congr_fun hπ (g x)

end LinearMap
