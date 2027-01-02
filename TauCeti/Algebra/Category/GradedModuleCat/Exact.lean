/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# Exactness of composites of graded module maps

Precomposing the first map of an exact pair by a surjection preserves exactness.
This lets one splice two presentations at a time, without choosing an entire resolution.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe uk uA v
variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- Precomposing `i` with a surjection does not change its image, so it remains
exact with `q` on the underlying modules. -/
theorem exact_comp_of_surjective {P' K' P K : GradedModuleCat.{v} 𝒜}
    (p : P' ⟶ K') (i : K' ⟶ P) (q : P ⟶ K)
    (hp : Function.Surjective p.hom) (h : Function.Exact i.hom q.hom) :
    Function.Exact (p ≫ i).hom q.hom := by
  rw [hom_comp]
  exact hp.comp_exact_iff_exact.mpr h

end TauCeti.GradedModuleCat
