/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Set.Function

/-!
# Sets stable under the powers of an endomorphism

A set that an endomorphism of a module maps to itself is mapped to itself by every power of the
endomorphism. For submodules this is `Module.End.pow_apply_mem_of_forall_mem`. The version for sets
also applies to additive subgroups that are not submodules, for example to a lattice over a subring
of the scalars.

## Main results

* `Module.End.pow_apply_mem_of_mapsTo`: `(f ^ n) x ∈ S` for `x ∈ S`, if `f` maps `S` to itself.
-/

public section

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {f : End R M} {S : Set M}

/-- If `f` maps the set `S` to itself, then so does every power of `f`. -/
theorem pow_apply_mem_of_mapsTo (hf : Set.MapsTo f S S) (n : ℕ) {x : M} (hx : x ∈ S) :
    (f ^ n) x ∈ S := by
  rw [pow_apply_eq_iterate]
  exact hf.iterate n hx

end Module.End
