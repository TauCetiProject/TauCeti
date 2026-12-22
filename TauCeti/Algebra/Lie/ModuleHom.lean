/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic

/-!
# Morphisms of Lie modules

General lemmas on morphisms of Lie modules `M →ₗ⁅R,L⁆ N` that `Mathlib/Algebra/Lie/Basic.lean`
does not provide.

## Main results

* `LieModuleHom.ne_zero_of_injective`: an injective morphism out of a nontrivial Lie module is
  nonzero, the analogue of `LinearMap.ne_zero_of_injective`.
-/

public section

namespace LieModuleHom

variable {R L M N : Type*} [CommRing R] [LieRing L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- **An injective morphism out of a nontrivial Lie module is nonzero**: the analogue of
`LinearMap.ne_zero_of_injective`. -/
theorem ne_zero_of_injective [Nontrivial M] {f : M →ₗ⁅R,L⁆ N} (hf : Function.Injective f) :
    f ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (hf (by simp))

end LieModuleHom
