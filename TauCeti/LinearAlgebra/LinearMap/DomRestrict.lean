/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# The kernel of a restricted linear map

For a submodule `V` of `M` and a linear map `g : M → N`, the kernel of the restriction
`g.domRestrict V` is the part `V ⊓ ker g` of `V` on which `g` vanishes: the inclusion of
`V ⊓ ker g` into `V` followed by `g.domRestrict V` is exact
(`LinearMap.exact_inclusion_inf_ker_domRestrict`).
-/

public section

namespace LinearMap

variable {R R₂ M N : Type*} [Semiring R] [Semiring R₂] {τ : R →+* R₂}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R₂ N]

/-- For a submodule `V` and a semilinear map `g`, the inclusion of `V ⊓ ker g` into `V` followed
by the restriction of `g` to `V` is exact. -/
theorem exact_inclusion_inf_ker_domRestrict (V : Submodule R M) (g : M →ₛₗ[τ] N) :
    Function.Exact (Submodule.inclusion (inf_le_left : V ⊓ ker g ≤ V)) (g.domRestrict V) := by
  rintro ⟨x, hx⟩
  constructor
  · intro h
    exact ⟨⟨x, hx, h⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    rw [← h]
    exact (Submodule.mem_inf.1 hy).2

end LinearMap
