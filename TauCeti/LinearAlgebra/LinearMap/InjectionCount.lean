/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting injective linear maps

The number of injective (semi)linear maps between two modules depends only on the isomorphism
classes of the modules. Together with a decomposition of the source this reduces a count to one for
a convenient representative; see `TauCeti.Algebra.Module.Torsion.CyclicPower.InjectionCount` for
finite sums of cyclic modules. Surjective linear maps are counted in
`TauCeti.LinearAlgebra.LinearMap.SurjectionCount`.

## Main results

* `LinearEquiv.natCard_injective_congr`: the number of injective semilinear maps between two modules
  is invariant under semilinear equivalences of the source and of the target.
-/

public section

namespace LinearEquiv

variable {R₁ R₂ S₁ S₂ M₁ M₂ N₁ N₂ : Type*} [Semiring R₁] [Semiring R₂] [Semiring S₁] [Semiring S₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [Module R₁ M₁] [Module R₂ M₂] [Module S₁ N₁] [Module S₂ N₂]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  {τ₁₂ : S₁ →+* S₂} {τ₂₁ : S₂ →+* S₁} [RingHomInvPair τ₁₂ τ₂₁] [RingHomInvPair τ₂₁ τ₁₂]
  {ρ₁ : R₁ →+* S₁} {ρ₂ : R₂ →+* S₂}

/-- The number of injective semilinear maps between two modules is invariant under semilinear
equivalences of the source and of the target. -/
theorem natCard_injective_congr {ρ₁₂ : R₁ →+* S₂} {ρ₂₁ : R₂ →+* S₁}
    [RingHomCompTriple ρ₁ τ₁₂ ρ₁₂] [RingHomCompTriple σ₂₁ ρ₁₂ ρ₂]
    [RingHomCompTriple ρ₂ τ₂₁ ρ₂₁] [RingHomCompTriple σ₁₂ ρ₂₁ ρ₁]
    (e : M₁ ≃ₛₗ[σ₁₂] M₂) (e' : N₁ ≃ₛₗ[τ₁₂] N₂) :
    Nat.card {φ : M₁ →ₛₗ[ρ₁] N₁ // Function.Injective φ} =
      Nat.card {φ : M₂ →ₛₗ[ρ₂] N₂ // Function.Injective φ} :=
  Nat.card_congr ((e.arrowCongrAddEquiv e').toEquiv.subtypeEquiv fun φ ↦
    ((EquivLike.injective_comp e.symm (e' ∘ φ)).trans (EquivLike.comp_injective φ e')).symm)

end LinearEquiv
