/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Parametrizing an affine subspace by its direction

For an affine subspace of a module constructed from a point and a submodule, translation of the
submodule by the point parametrizes the affine subspace.
-/

public section

namespace AffineSubspace

/-- Translating a submodule by `a` parametrizes the affine subspace through `a` with that
direction. -/
theorem range_add_coe_eq_mk' {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (a : E) (U : Submodule 𝕜 E) :
    Set.range (fun v : U ↦ a + (v : E)) = (AffineSubspace.mk' a U : Set E) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro hx
    exact ⟨⟨x - a, AffineSubspace.mem_mk'.mp hx⟩, by simp [add_comm a]⟩

end AffineSubspace
