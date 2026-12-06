/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.TensorProduct.Transport

/-!
# Pure-tensor equivariance of base-change transport for representations

Specializes `LinearEquiv.congrLeft_baseChange_tmul_equivariant` to an equivariant linear equivalence
`e : Representation.Equiv ρ₁ ρ₂` of representations of a monoid `G`.

## Provenance

* Inspired by the period-map transport architecture in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace Representation.Equiv

/-- Specialization of `LinearEquiv.congrLeft_baseChange_tmul_equivariant` to an equivariant linear
equivalence `e : Representation.Equiv ρ₁ ρ₂` of representations of a monoid `G`. -/
theorem congrLeft_baseChange_tmul_equivariant {k K G V₁ V₂ H : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid H] [Module K H]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (J : K ⊗[k] V₁ →ₗ[K] H) (e : Representation.Equiv ρ₁ ρ₂)
    (g : G) (σ : K → K) (β : H → H)
    (hJ : ∀ (a : K) (x : V₁), J (σ a ⊗ₜ[k] ρ₁ g x) = β (J (a ⊗ₜ[k] x)))
    (a : K) (y : V₂) :
    (e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J (σ a ⊗ₜ[k] ρ₂ g y) =
      β ((e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J (a ⊗ₜ[k] y)) :=
  LinearEquiv.congrLeft_baseChange_tmul_equivariant J e.toLinearEquiv σ (ρ₁ g) (ρ₂ g) β
    (fun x ↦ by
      have hρ := Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g x
      rw [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.toLinearEquiv_apply]
      simpa only [Representation.Equiv.coe_toIntertwiningMap] using hρ)
    hJ a y

end Representation.Equiv
