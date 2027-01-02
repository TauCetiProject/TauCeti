/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# The kernel of a restricted linear map

For a submodule `V` of `M` and a linear map `g : M → N`, the kernel of the restriction
`g.domRestrict V` is the part `V ⊓ ker g` of `V` on which `g` vanishes: the inclusion of
`V ⊓ ker g` into `V` followed by `g.domRestrict V` is exact
(`LinearMap.exact_inclusion_inf_ker_domRestrict`).

If `V` is a complement of `ker g`, the restriction of `g` to `V` is an isomorphism onto the range of
`g` (`LinearMap.kerComplementEquivRange`). So a solvable equation `g x = y` has exactly one solution
in `V` (`LinearMap.existsUnique_apply_eq_and_mem_of_isCompl`).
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

/-- **The solution in a complement of the kernel.** If `K` is a complement of the kernel of a linear
map `f` and `y` is in the range of `f`, then `f x = y` has exactly one solution `x ∈ K`. -/
theorem existsUnique_apply_eq_and_mem_of_isCompl {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {K : Submodule R M}
    (hK : IsCompl (ker f) K) {y : N} (hy : y ∈ range f) : ∃! x, f x = y ∧ x ∈ K := by
  obtain ⟨x, hx, huniq⟩ := (f.kerComplementEquivRange hK.symm).bijective.existsUnique ⟨y, hy⟩
  refine ⟨x, ⟨by simpa [Subtype.ext_iff] using hx, x.property⟩, fun x' ⟨hx'y, hx'⟩ ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨x', hx'⟩ (by simpa [Subtype.ext_iff] using hx'y))

end LinearMap
