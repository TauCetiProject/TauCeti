/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Extensions of free modules are free

A module `M` with a linear map `f` out of it is an extension of the range of `f` by its kernel. If
both are free then the extension splits, so `M` is free. In the category of modules over a ring this
is Mathlib's `Module.free_shortExact`; the unbundled form here allows the range to lie in another
universe.

## Main results

* `Module.Free.of_ker_of_range`: a module is free if the kernel and the range of a linear map out of
  it are.
-/

public section

/-- **Extensions of free modules are free.** If the kernel and the range of a linear map out of `M`
are free, then `M` is free. -/
theorem Module.Free.of_ker_of_range {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) [Module.Free R (LinearMap.ker f)]
    [Module.Free R (LinearMap.range f)] : Module.Free R M := by
  have : Module.Free R (M ⧸ LinearMap.ker f) := .of_equiv f.quotKerEquivRange.symm
  obtain ⟨q, hq⟩ := (LinearMap.ker f).isComplemented_of_projective_quotient
  have : Module.Free R q := .of_equiv (Submodule.quotientEquivOfIsCompl _ _ hq)
  exact .of_equiv (Submodule.prodEquivOfIsCompl _ _ hq)
