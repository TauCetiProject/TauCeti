/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Pairs
public import TauCeti.RepresentationTheory.Coinduced.KernelLift

/-!
# Chains and double-lift chains of kernel lifts

Let `k j` be kernels (`Representation.CoindKernel`) from the smooth coinduced vectors of stage `j`
to those of stage `j + 1`, with levels `K j`. The lift `(k j).lift` is bilinear in the datum and the
vector, so the chain of the first `m` lifts with data `Φ 0, …, Φ (m - 1)`,
`LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) m`, extends linearly to the tensors of the
data: this is `chainₗ`. The **double-lift chain** `doubleChainₗ` takes its data in pairs, in
`⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))`; it is `chainₗ` of length `2 * p` after flattening
the pairs, and on pure tensors it applies the lifts two at a time.

## Main definitions

* `Representation.CoindKernel.chainₗ`: the chain of lifts, linear in the tensor of the data.
* `Representation.CoindKernel.doubleChainₗ`: the double-lift chain on tensors of pairs of data.

## Main results

* `Representation.CoindKernel.chainₗ_tprod`: on a pure tensor, `chainₗ` is the composite of the
  lifts by the factors.
* `Representation.CoindKernel.doubleChainₗ_apply_eq_lift`: `doubleChainₗ` is the tensor-chain lift
  of the double steps `TauCeti.TensorChain.liftInPairs` of the lifts.
* `Representation.CoindKernel.doubleChainₗ_tprod`: on a pure tensor of pairs, the composite of the
  double steps by the pairs.
* `Representation.CoindKernel.doubleChainₗ_tprod_tmul`: on a pure tensor of pure pairs, the chain
  of all `2 * p` lifts.

## Provenance

Adapted from `New.chain` and `New.doubleLiftChain` in
[grh-lean's `New/UpperBound/Objects/LiftChains.lean` at `72fead1`][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC), there for theta kernels between algebraic modular
forms on standard definite unitary groups and for a fixed sequence of data; here for kernels
between smooth vectors of any coinduced representations, and linear in the tensor of the data.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section
noncomputable section

open TauCeti
open scoped TensorProduct

namespace Representation.CoindKernel

variable {R : Type*} [CommSemiring R] {H G W S : ℕ → Type*} [∀ j, Group (H j)] [∀ j, Group (G j)]
  [∀ j, TopologicalSpace (G j)] [∀ j, SeparatelyContinuousMul (G j)] [∀ j, AddCommGroup (W j)]
  [∀ j, Module R (W j)] [∀ j, Module ℚ (W j)] [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {φ : ∀ j, H j →* G j} {σ : ∀ j, Representation R (H j) (W j)}
  (k : ∀ j, CoindKernel (φ j) (φ (j + 1)) (σ j) (σ (j + 1)) (S j)) {K : ∀ j, Subgroup (G j)}
  (hK : ∀ j, HasFiniteType (φ j).range (K j))

/-- The **chain of the first `m` lifts**, linear in the tensor of the data: on `⨂ Φ` it is
`LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) m` (`chainₗ_tprod`). -/
def chainₗ (m : ℕ) :
    (⨂[R] i : Fin m, S i) →ₗ[R] (coind (φ 0) (σ 0)).smoothVectors.toSubmodule →ₗ[R]
      (coind (φ m) (σ m)).smoothVectors.toSubmodule :=
  (TensorChain.liftₗ (M := fun j ↦ (coind (φ j) (σ j)).smoothVectors.toSubmodule)
    (fun j ↦ (k j).lift (hK j)) m).flip

/-- `chainₗ` at a tensor `z` and a vector `f` is the tensor-chain lift of the lifts from `f`. -/
theorem chainₗ_apply (m : ℕ) (z : ⨂[R] i : Fin m, S i)
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) :
    chainₗ k hK m z f =
      TensorChain.lift (M := fun j ↦ (coind (φ j) (σ j)).smoothVectors.toSubmodule)
        (fun j ↦ (k j).lift (hK j)) f m z := by
  simp only [chainₗ, LinearMap.flip_apply, TensorChain.liftₗ_apply]

/-- On the pure tensor of the data `Φ j`, `chainₗ` is the composite of the lifts by the `Φ j`. -/
@[simp]
theorem chainₗ_tprod (m : ℕ) (Φ : ∀ j, S j) :
    chainₗ k hK m (PiTensorProduct.tprod R fun i : Fin m ↦ Φ i) =
      LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) m := by
  ext f
  rw [chainₗ_apply, TensorChain.lift_tprod_nat]

/-- The **double-lift chain** of length `2 * p`, with data in pairs: `chainₗ` after flattening
`⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))` into `⨂[R] j : Fin (2 * p), S j`. -/
def doubleChainₗ (p : ℕ) :
    (⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) →ₗ[R]
      (coind (φ 0) (σ 0)).smoothVectors.toSubmodule →ₗ[R]
        (coind (φ (2 * p)) (σ (2 * p))).smoothVectors.toSubmodule :=
  chainₗ k hK (2 * p) ∘ₗ TauCeti.PiTensorProduct.ofPairsMap R S p

/-- `doubleChainₗ` is `chainₗ` after flattening the pairs. -/
theorem doubleChainₗ_apply (p : ℕ) (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    doubleChainₗ k hK p z = chainₗ k hK (2 * p) (TauCeti.PiTensorProduct.ofPairsMap R S p z) :=
  (rfl)

/-- `doubleChainₗ` at `z` and `f` is the tensor-chain lift from `f` of the double steps
`TauCeti.TensorChain.liftInPairs`, each composing two consecutive lifts. -/
theorem doubleChainₗ_apply_eq_lift (p : ℕ)
    (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1)))
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) :
    doubleChainₗ k hK p z f =
      TensorChain.lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1))
        (M := fun i ↦ (coind (φ (2 * i)) (σ (2 * i))).smoothVectors.toSubmodule)
        (TensorChain.liftInPairs fun j ↦ (k j).lift (hK j)) f p z := by
  rw [doubleChainₗ_apply, chainₗ_apply, TensorChain.lift_ofPairsMap_apply]

/-- On the pure tensor of pairs `τ i`, `doubleChainₗ` is the composite of the double steps
`TauCeti.TensorChain.liftInPairs` of the lifts by the `τ i` (`New.doubleLiftChain`). -/
@[simp]
theorem doubleChainₗ_tprod (p : ℕ) (τ : ∀ i, S (2 * i) ⊗[R] S (2 * i + 1)) :
    doubleChainₗ k hK p (PiTensorProduct.tprod R fun i : Fin p ↦ τ i) =
      LinearMap.compUpTo
        (M := fun i ↦ (coind (φ (2 * i)) (σ (2 * i))).smoothVectors.toSubmodule)
        (fun i ↦ TensorChain.liftInPairs (fun j ↦ (k j).lift (hK j)) i (τ i)) p := by
  ext f
  rw [doubleChainₗ_apply_eq_lift, TensorChain.lift_tprod_nat]

/-- On the pure tensor of the pure pairs `Φ (2 * i) ⊗ₜ Φ (2 * i + 1)`, `doubleChainₗ` is the
composite of all `2 * p` lifts by the `Φ j`. -/
theorem doubleChainₗ_tprod_tmul (p : ℕ) (Φ : ∀ j, S j) :
    doubleChainₗ k hK p (PiTensorProduct.tprod R fun i : Fin p ↦ Φ (2 * i) ⊗ₜ[R] Φ (2 * i + 1)) =
      LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) (2 * p) := by
  rw [doubleChainₗ_apply, TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul, chainₗ_tprod]

end Representation.CoindKernel
