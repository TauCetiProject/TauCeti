/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Linear maps sending a basis into a submodule

* `Module.Basis.apply_mem_of_forall_mem`: a linear map takes values in a submodule if it
  sends every vector of a basis into that submodule.
-/

public section

namespace Module.Basis

/-- Let `M` and `N` be modules over a semiring `R`. If a linear map `f` from `M` to `N`
sends every vector of the basis `b` of `M` into the submodule `p` of `N`, then `f a` is in
`p` for every `a` in `M`. -/
theorem apply_mem_of_forall_mem {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (b : Basis ι R M) (f : M →ₗ[R] N)
    {p : Submodule R N} (hb : ∀ i, f (b i) ∈ p) (a : M) : f a ∈ p := by
  have h : p.comap f = ⊤ := (Submodule.eq_top_iff_forall_basis_mem b).mpr hb
  exact Submodule.mem_comap.mp (h.symm ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule R M)))

end Module.Basis
