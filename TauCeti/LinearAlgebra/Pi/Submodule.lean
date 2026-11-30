/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

/-!
# Splitting submodules of a product

When the coordinate projections of a finite product are scalar actions, every submodule
is the product of its coordinate submodules.
-/

public section

namespace Submodule

/-- When every coordinate projection is a scalar action, every submodule splits into its
coordinate submodules. -/
def piEquivOfScalarAction {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) :
    Submodule R (∀ k, X k) ≃ (∀ k, Submodule R (X k)) := by
  refine
    { toFun := fun N k ↦ N.comap (LinearMap.single R X k)
      invFun := fun N ↦ Submodule.pi Set.univ N
      left_inv := ?_
      right_inv := ?_ }
  · intro N
    ext x
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_comap,
      LinearMap.single_apply]
    refine ⟨fun hx ↦ ?_, fun hx k ↦ ?_⟩
    · rw [← Finset.univ_sum_single x]
      exact N.sum_mem fun k _ ↦ hx k
    · obtain ⟨r, hr⟩ := h k
      have he : Pi.single k (x k) = r • x := by
        funext l
        rw [Pi.smul_apply, hr]
        by_cases hl : l = k
        · subst l
          simp
        · simp [hl]
      exact he ▸ N.smul_mem r hx
  · intro N
    funext k
    ext x
    simp only [Submodule.mem_comap, LinearMap.single_apply, Submodule.mem_pi, Set.mem_univ,
      true_implies]
    refine ⟨fun hx ↦ by simpa using hx k, fun hx l ↦ ?_⟩
    by_cases hl : l = k
    · subst l
      simpa using hx
    · simp [Pi.single_eq_of_ne hl]

/-- The forward scalar-action splitting takes the preimage under each coordinate inclusion. -/
@[simp]
theorem piEquivOfScalarAction_apply {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (N : Submodule R (∀ k, X k)) (k : ι) :
    piEquivOfScalarAction X h N k = N.comap (LinearMap.single R X k) :=
  (rfl)

/-- The inverse of the scalar-action splitting forms the product submodule. -/
@[simp]
theorem piEquivOfScalarAction_symm_apply {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (N : ∀ k, Submodule R (X k)) :
    (piEquivOfScalarAction X h).symm N = Submodule.pi Set.univ N :=
  (rfl)

end Submodule
