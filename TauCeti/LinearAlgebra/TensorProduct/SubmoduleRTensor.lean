/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic

/-!
# Restricting an identification `M ≅ N ⊗ W` to submodules

Let `e : M ≃ₗ[R] N ⊗[R] W` be a linear equivalence with `W` flat, and let `p` and `q` be
submodules of `M` and `N` such that `e` carries `p` onto the image of `q ⊗ W` in `N ⊗ W`. Since
`W` is flat, `q ⊗ W → N ⊗ W` is injective, so `e` restricts to an identification
`p ≃ₗ[R] q ⊗[R] W` (`LinearEquiv.ofSubmodulesRTensor`), which followed by that inclusion is `e`
(`LinearEquiv.rTensor_subtype_ofSubmodulesRTensor`). This is the counterpart of Mathlib's
`LinearEquiv.ofSubmodules` when the target submodule is a tensor product.
-/

public section

open scoped TensorProduct

namespace LinearEquiv

variable {R M N W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid W] [Module R W] [Module.Flat R W]

/-- **The restriction of an identification `M ≅ N ⊗ W` to submodules**: if `e` carries `p` onto
the image of `q ⊗ W` in `N ⊗ W`, for `W` flat, then `e` restricts to `p ≃ₗ[R] q ⊗[R] W`
(`LinearEquiv.rTensor_subtype_ofSubmodulesRTensor`). -/
noncomputable def ofSubmodulesRTensor (e : M ≃ₗ[R] N ⊗[R] W) (p : Submodule R M)
    (q : Submodule R N) (h : p.map e.toLinearMap = LinearMap.range (q.subtype.rTensor W)) :
    p ≃ₗ[R] q ⊗[R] W :=
  (e.ofSubmodules _ _ h).trans
    (LinearEquiv.ofInjective _ (Module.Flat.rTensor_preserves_injective_linearMap _
      q.injective_subtype)).symm

/-- The restriction `p ≃ₗ[R] q ⊗[R] W` of `e`, followed by the inclusion of `q ⊗ W` into `N ⊗ W`,
is `e`. -/
@[simp]
theorem rTensor_subtype_ofSubmodulesRTensor (e : M ≃ₗ[R] N ⊗[R] W) (p : Submodule R M)
    (q : Submodule R N) (h : p.map e.toLinearMap = LinearMap.range (q.subtype.rTensor W))
    (v : p) :
    q.subtype.rTensor W (e.ofSubmodulesRTensor p q h v) = e v := by
  rw [ofSubmodulesRTensor, LinearEquiv.trans_apply,
    ← LinearEquiv.ofInjective_apply (h := Module.Flat.rTensor_preserves_injective_linearMap _
      q.injective_subtype), LinearEquiv.apply_symm_apply, LinearEquiv.ofSubmodules_apply]

end LinearEquiv
