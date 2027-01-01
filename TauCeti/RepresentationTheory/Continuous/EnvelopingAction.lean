/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Enveloping algebras acting by continuous operators

Let `L` be a Lie algebra over `R`, for instance the Lie algebra of a real Lie group, and let `A` be
a commutative `R`-algebra, for instance `ℂ`. Let the enveloping algebra of `A ⊗[R] L` act by
continuous operators on a topological module `V` over `A`, through an algebra homomorphism `ρ`.
This file defines the action of `L` on a vector `v` of `V`, as the `R`-linear map
`x ↦ ρ (ι (1 ⊗ x)) v`. If `ρ` is the derived action of a representation of a Lie group, this is the
derivative of the orbit map of `v` at the identity.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.derivedActionₗ`: the `R`-linear map `x ↦ ρ (ι (1 ⊗ x)) v`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.derivedActionₗ_bracket`: compatibility with the bracket.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A L V : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V] [Module A V]
  [IsScalarTower R A V] [ContinuousConstSMul A V]

/-- **The derived action on a vector**: for an action `ρ` of the enveloping algebra of `A ⊗[R] L` on
`V` by continuous operators and a vector `v`, the `R`-linear map `x ↦ ρ (ι (1 ⊗ x)) v` on `L`. -/
noncomputable def derivedActionₗ (ρ : UniversalEnvelopingAlgebra A (A ⊗[R] L) →ₐ[A] (V →L[A] V))
    (v : V) : L →ₗ[R] V :=
  ((LinearMap.applyₗ v ∘ₗ ContinuousLinearMap.coeLM A ∘ₗ ρ.toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.ι A : (A ⊗[R] L) →ₗ⁅A⁆ _).toLinearMap).restrictScalars R) ∘ₗ
    TensorProduct.mk R A L 1

@[simp]
theorem derivedActionₗ_apply (ρ : UniversalEnvelopingAlgebra A (A ⊗[R] L) →ₐ[A] (V →L[A] V)) (v : V)
    (x : L) : derivedActionₗ ρ v x = ρ (UniversalEnvelopingAlgebra.ι A (1 ⊗ₜ[R] x)) v :=
  (rfl)

/-- The derived action is compatible with brackets: `ρ(x) ρ(y) v + ρ([y, x]) v = ρ(y) ρ(x) v`. -/
theorem derivedActionₗ_bracket (ρ : UniversalEnvelopingAlgebra A (A ⊗[R] L) →ₐ[A] (V →L[A] V))
    (v : V) (x y : L) :
    ρ (UniversalEnvelopingAlgebra.ι A (1 ⊗ₜ[R] x)) (derivedActionₗ ρ v y) +
        derivedActionₗ ρ v ⁅y, x⁆ =
      ρ (UniversalEnvelopingAlgebra.ι A (1 ⊗ₜ[R] y)) (derivedActionₗ ρ v x) := by
  have h : (1 : A) ⊗ₜ[R] ⁅y, x⁆ = ⁅(1 : A) ⊗ₜ[R] y, (1 : A) ⊗ₜ[R] x⁆ := by simp
  simp only [derivedActionₗ_apply, h, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
    map_mul, mul_apply_eq_comp, sub_apply, add_sub_cancel]

end TauCeti.UniversalEnvelopingAlgebra
