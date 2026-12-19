/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range

import TauCeti.GroupTheory.Coset.Fiber

/-!
# Fibers of linear maps

An inhabited fiber of a linear map is a translate of its kernel. This file records the exact
criterion for a realizable target to have a unique preimage.

## Main results

* `LinearMap.existsUnique_preimage_iff_ker_eq_bot`: a realizable target has a unique preimage
  exactly when the kernel is trivial.
-/

public section

namespace LinearMap

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommGroup M] [AddCommMonoid N]
  [Module R M] [Module S N] {σ : R →+* S}

/-- A target in the range of a linear map has a unique preimage exactly when the kernel is
trivial. The range hypothesis supplies existence; no surjectivity assumption is required.
Only the domain needs additive inverses. -/
theorem existsUnique_preimage_iff_ker_eq_bot (f : M →ₛₗ[σ] N) {y : N}
    (hy : y ∈ Set.range f) : (∃! x, f x = y) ↔ LinearMap.ker f = ⊥ := by
  refine (f.toAddMonoidHom.existsUnique_preimage_iff_ker_eq_bot hy).trans ?_
  constructor
  · intro hker
    exact LinearMap.ker_eq_bot_of_injective (f.toAddMonoidHom.ker_eq_bot_iff.mp hker)
  · intro hker
    apply bot_unique
    intro x hx
    exact AddSubgroup.mem_bot.mpr (LinearMap.ker_eq_bot'.mp hker x
      (AddMonoidHom.mem_ker.mp hx))

end LinearMap

end
