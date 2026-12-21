/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Factoring through an injective linear map

Range containment suffices to factor a map through an embedding, with no
projectivity assumption on its source.
-/

public section

namespace TauCeti

/-- A map whose image lies in the range of an embedding factors through that embedding. -/
theorem exists_comp_eq_of_injective_of_range_le {A L M N : Type*} [Semiring A]
    [AddCommMonoid L] [Module A L] [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module A N] {f : L →ₗ[A] M} {g : N →ₗ[A] M}
    (hf : Function.Injective f) (hr : LinearMap.range g ≤ LinearMap.range f) :
    ∃ u : N →ₗ[A] L, f ∘ₗ u = g := by
  refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
    g.codRestrict _ (fun x ↦ hr (LinearMap.mem_range_self g x)), ?_⟩
  ext x
  exact congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply _)

end TauCeti
