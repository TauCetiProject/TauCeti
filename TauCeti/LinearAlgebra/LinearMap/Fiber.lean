/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker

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

/-- A semilinear map with additive inverses only in its domain is injective exactly when
its kernel is trivial. -/
theorem ker_eq_bot_iff_injective_of_addCommMonoid (f : M →ₛₗ[σ] N) :
    LinearMap.ker f = ⊥ ↔ Function.Injective f := by
  rw [← LinearMap.toAddMonoidHom_coe, ← AddMonoidHom.ker_eq_bot_iff]
  simp only [LinearMap.ker_eq_bot', AddSubgroup.eq_bot_iff_forall,
    AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]

/-- A target in the range of a linear map has a unique preimage exactly when the kernel is
trivial. The range hypothesis supplies existence; no surjectivity assumption is required.
Only the domain needs additive inverses. -/
theorem existsUnique_preimage_iff_ker_eq_bot (f : M →ₛₗ[σ] N) {y : N}
    (hy : y ∈ Set.range f) : (∃! x, f x = y) ↔ LinearMap.ker f = ⊥ := by
  rw [ker_eq_bot_iff_injective_of_addCommMonoid]
  constructor
  · rintro ⟨x, hx, hu⟩
    apply (ker_eq_bot_iff_injective_of_addCommMonoid f).mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hsum : f (x + z) = y := by rw [map_add, hx, hz, add_zero]
    exact add_left_cancel (show x + z = x + 0 by simpa only [add_zero] using hu _ hsum)
  · intro hf
    exact hf.existsUnique_iff_exists.mpr hy

end LinearMap

end
