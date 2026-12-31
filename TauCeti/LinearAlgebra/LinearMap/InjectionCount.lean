/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.LinearAlgebra.LinearIndependent.Card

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
* `TauCeti.natCard_linearMap_injective`: the number of injective linear maps between two
  finite-dimensional spaces over a finite division ring. They are the linearly independent families
  of images of a basis of the source, counted by `TauCeti.natCard_linearIndependent`.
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

namespace TauCeti

open Module

/-- **Counting injective linear maps.** For finite-dimensional spaces `W` of dimension `k` and `V`
of dimension `n` over a division ring with `q` elements, the injective linear maps `W → V` number
`∏_{i<k} (q^n - q^i)`, which is zero for `n < k`. -/
theorem natCard_linearMap_injective (K W V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nat.card {φ : W →ₗ[K] V // Function.Injective φ} =
      ∏ i : Fin (finrank K W), (Nat.card K ^ finrank K V - Nat.card K ^ i.val) := by
  have : Finite V := Module.finite_of_finite K
  let b := finBasis K W
  let e : (W →ₗ[K] V) ≃ (Fin (finrank K W) → V) := (b.constr ℕ).symm.toEquiv
  have he (φ : W →ₗ[K] V) : e φ = φ ∘ b := funext fun i ↦ b.constr_symm_apply ℕ φ i
  have h (φ : W →ₗ[K] V) : Function.Injective φ ↔ LinearIndependent K (e φ) := by
    refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
    · rw [he]
      exact b.linearIndependent.map' φ (LinearMap.ker_eq_bot.mpr hφ)
    simpa [e] using b.injective_constr_of_linearIndependent (R₂ := ℕ) hφ
  rw [Nat.card_congr (e.subtypeEquiv (q := fun v ↦ LinearIndependent K v) h),
    natCard_linearIndependent, Nat.card_fin]

end TauCeti
