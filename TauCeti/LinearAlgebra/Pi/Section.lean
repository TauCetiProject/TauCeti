/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Sections of projections from products of modules

Let `f` be a linear map into a product. If every component of `f` factors through its
`j`-th component, then the `j`-th projection has a section that recovers `f` from that
component. The factors may be different modules and the index type may be infinite.
-/

public section

namespace LinearMap

/-- If a component of a map to a product generates all components by postcomposition,
its projection admits a section carrying that component back to the given map. -/
theorem exists_proj_comp_eq_id_of_forall_factor {A : Type*} [Semiring A]
    {ι : Type*} {P : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module A (P i)]
    {T : Type*} [AddCommMonoid T] [Module A T] (f : T →ₗ[A] ∀ i, P i) (j : ι)
    (h : ∀ i, ∃ a : P j →ₗ[A] P i, a ∘ₗ (proj j ∘ₗ f) = proj i ∘ₗ f) :
    ∃ s : P j →ₗ[A] ∀ i, P i, proj j ∘ₗ s = LinearMap.id ∧ s ∘ₗ (proj j ∘ₗ f) = f := by
  classical
  choose a ha using h
  refine ⟨LinearMap.pi (Function.update a j LinearMap.id), ?_, ?_⟩
  · rw [proj_pi, Function.update_self]
  · ext x i
    simp only [comp_apply, pi_apply, proj_apply]
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self, id_apply]
    · rw [Function.update_of_ne hij]
      simpa only [comp_apply, proj_apply] using LinearMap.congr_fun (ha i) x

end LinearMap
