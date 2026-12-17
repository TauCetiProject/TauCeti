/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Fibers of linear maps

An inhabited fiber of a linear map is a translate of its kernel. This file records the resulting
equivalence and the exact criterion for a realizable target to have a unique preimage.

## Main results

* `LinearMap.kerEquivFiber`: the kernel is equivalent to any fiber with a chosen base point.
* `LinearMap.existsUnique_preimage_iff_ker_eq_bot`: a realizable target has a unique preimage
  exactly when the kernel is trivial.
-/

public section

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Translation by a chosen preimage identifies the kernel of a linear map with that fiber. -/
def kerEquivFiber (f : M →ₗ[R] N) {y : N} (x₀ : M) (hx₀ : f x₀ = y) :
    LinearMap.ker f ≃ {x : M // f x = y} where
  toFun k := ⟨x₀ + k, by simp [hx₀]⟩
  invFun x := ⟨x - x₀, by simp [x.property, hx₀]⟩
  left_inv k := by ext; simp
  right_inv x := by ext; simp

@[simp]
theorem kerEquivFiber_apply (f : M →ₗ[R] N) {y : N} (x₀ : M) (hx₀ : f x₀ = y)
    (k : LinearMap.ker f) : (f.kerEquivFiber x₀ hx₀ k : M) = x₀ + k := by
  rfl

@[simp]
theorem kerEquivFiber_symm_apply (f : M →ₗ[R] N) {y : N} (x₀ : M) (hx₀ : f x₀ = y)
    (x : {x : M // f x = y}) : ((f.kerEquivFiber x₀ hx₀).symm x : M) = x - x₀ := by
  rfl

/-- A target in the range of a linear map has a unique preimage exactly when the kernel is
trivial. The range hypothesis supplies existence; no surjectivity assumption is required. -/
theorem existsUnique_preimage_iff_ker_eq_bot (f : M →ₗ[R] N) {y : N}
    (hy : y ∈ LinearMap.range f) : (∃! x, f x = y) ↔ LinearMap.ker f = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hy
  constructor
  · intro h
    rw [eq_bot_iff]
    intro k hk
    have hk' : f (x₀ + k) = y := by simp [hx₀, LinearMap.mem_ker.mp hk]
    have : x₀ + k = x₀ := h.unique hk' hx₀
    simpa using this
  · intro hker
    refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
    have hmem : x - x₀ ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hx, hx₀, sub_self]
    rw [hker] at hmem
    exact sub_eq_zero.mp (by simpa using hmem)

end LinearMap

end
