/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The source of an injective linear map as a submodule of a module equivalent to the target

An injective linear map `f : H → N` identifies `H` with its range (`LinearEquiv.ofInjective`). When
`N` is known through a linear equivalence `e : M ≃ N`, the range corresponds to a submodule `p` of
`M`, and `LinearMap.equivOfMemIffApplyMemRange` is the resulting equivalence `H ≃ p`. It is
characterised by `LinearMap.apply_equivOfMemIffApplyMemRange`: `e` sends the image of `x` to `f x`.
-/

public section

namespace LinearMap

variable {R H M N : Type*} [Semiring R] [AddCommMonoid H] [Module R H] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N]

/-- The equivalence of the source of an injective linear map `f : H → N` with the submodule `p` of
`M` which corresponds to the range of `f` under a linear equivalence `e : M ≃ N`. -/
noncomputable def equivOfMemIffApplyMemRange (f : H →ₗ[R] N) (hf : Function.Injective f)
    (e : M ≃ₗ[R] N) (p : Submodule R M) (h : ∀ a, a ∈ p ↔ e a ∈ range f) : H ≃ₗ[R] p :=
  (LinearEquiv.ofInjective f hf).trans (e.ofSubmodules p (range f) (SetLike.ext fun n ↦ by
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply])).symm

/-- The equivalence `e` sends the element of `p` corresponding to `x` to `f x`. -/
@[simp]
theorem apply_equivOfMemIffApplyMemRange (f : H →ₗ[R] N) (hf : Function.Injective f)
    (e : M ≃ₗ[R] N) (p : Submodule R M) (h : ∀ a, a ∈ p ↔ e a ∈ range f) (x : H) :
    e (f.equivOfMemIffApplyMemRange hf e p h x) = f x := by
  rw [equivOfMemIffApplyMemRange, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.ofInjective_apply]

end LinearMap
