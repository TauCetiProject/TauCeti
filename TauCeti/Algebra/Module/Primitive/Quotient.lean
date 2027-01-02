/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The quotient of a lattice by a primitive vector

The quotient of a torsion-free integer module by the span of a primitive vector is torsion-free.

## Main results

* `TauCeti.IsPrimitive.isTorsionFree_quotient_span_singleton`: the quotient of a torsion-free
  integer module by the span of a primitive vector is torsion-free.
-/

public section

namespace TauCeti

/-- The quotient of a torsion-free integer module by the span of a primitive vector is
torsion-free. The `ℤ`-module structure may be any one: all of them agree with the canonical
structure, through which primitivity is defined. -/
theorem IsPrimitive.isTorsionFree_quotient_span_singleton {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.IsTorsionFree ℤ M] {v : M} (hv : IsPrimitive v) :
    Module.IsTorsionFree ℤ (M ⧸ ℤ ∙ v) := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact Submodule.isTorsionFree_quotient_iff.2 fun _ _ hk => hv.mem_span_singleton_of_zsmul_mem
    hk.ne_zero

end TauCeti
