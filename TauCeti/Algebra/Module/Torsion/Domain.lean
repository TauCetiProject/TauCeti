/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Torsion elements over a domain

Over a commutative domain every nonzero scalar is a nonzerodivisor, so an element of a module is
torsion exactly when its annihilator `Ideal.torsionOf R M x` is nonzero
(`Ideal.torsionOf_ne_bot_iff_mem_torsion`). Thus a cyclic submodule `R ∙ x` is either free of
rank one, when the annihilator vanishes, or contained in the torsion submodule; this is the
dichotomy between the free and the torsion summands of a cyclic decomposition.
-/

public section

namespace Ideal

/-- Over a domain, an element is torsion exactly when its annihilator is nonzero: every nonzero
scalar is a nonzerodivisor. -/
theorem torsionOf_ne_bot_iff_mem_torsion {R M : Type*} [CommSemiring R] [IsDomain R]
    [AddCommMonoid M] [Module R M] {x : M} :
    torsionOf R M x ≠ ⊥ ↔ x ∈ Submodule.torsion R M := by
  rw [Submodule.mem_torsion_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨a, ha, ha0⟩
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, (mem_torsionOf_iff x a).1 ha⟩
  · rintro ⟨⟨a, ha⟩, hax⟩
    exact ⟨a, (mem_torsionOf_iff x a).2 hax, nonZeroDivisors.ne_zero ha⟩

end Ideal
