/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Finsupp.Single

/-!
# Injectivity, surjectivity, and endomorphism lifting for `Finsupp.mapRange`

For a nonempty index type `α`, `Finsupp.mapRange f hf : (α →₀ M) → (α →₀ N)` is injective
(respectively surjective) if and only if `f` is (`Finsupp.mapRange_injective_iff`,
`Finsupp.mapRange_surjective_iff`).

For any `R`-module `M` and index type `α`, `Finsupp.mapRangeEndHom` lifts an `R`-linear
endomorphism of `M` coordinatewise to an `R`-linear endomorphism of `α →₀ M` as a ring
homomorphism `Module.End R M →+* Module.End R (α →₀ M)`.
-/

public section

namespace Finsupp

section Nonempty

variable {α M N : Type*} [Zero M] [Zero N] [Nonempty α]

/-- Over a nonempty index type, `Finsupp.mapRange f hf` is injective iff `f` is injective. -/
theorem mapRange_injective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Injective (mapRange (α := α) f hf) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy ↦ ?_, mapRange_injective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact single_injective a (h (by simp [mapRange_single, hxy]))

/-- Over a nonempty index type, `Finsupp.mapRange f hf` is surjective iff `f` is surjective. -/
theorem mapRange_surjective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Surjective (mapRange (α := α) f hf) ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, mapRange_surjective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨x, hx⟩ := h (single a y)
  exact ⟨x a, by simpa using congrArg (fun g ↦ g a) hx⟩

end Nonempty

section EndHom

variable {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Coordinatewise lift of `R`-linear endomorphisms from `M` to `α →₀ M` as a ring homomorphism. -/
noncomputable def mapRangeEndHom : Module.End R M →+* Module.End R (α →₀ M) where
  toFun := mapRange.linearMap
  map_one' := LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp [mul_apply_eq_comp]
  map_zero' := LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp

/-- Evaluation of `Finsupp.mapRangeEndHom` at a coordinate. -/
@[simp]
theorem mapRangeEndHom_apply (f : Module.End R M) (x : α →₀ M) (a : α) :
    mapRangeEndHom f x a = f (x a) := by
  simp [mapRangeEndHom]

end EndHom

end Finsupp
