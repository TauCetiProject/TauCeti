/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Pairs
public import TauCeti.RepresentationTheory.Coinduced.KernelLift.Chain

/-!
# Double-lift chains of kernel lifts

Let `k j` be kernels (`Representation.CoindKernel`) from the smooth coinduced vectors of stage `j`
to those of stage `j + 1`, with levels `K j` of finite type for `j < 2 * p`. The chain of lifts
`Representation.CoindKernel.chainₗ` is linear in the tensor of the data. The **double-lift chain**
`doubleChainₗ` takes its data in pairs, in `⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))`; it is
`chainₗ` of length `2 * p` after flattening the pairs, and on pure tensors it applies the lifts two
at a time.

## Main definitions

* `Representation.CoindKernel.doubleChainₗ`: the double-lift chain on tensors of pairs of data.

## Main results

* `Representation.CoindKernel.doubleChainₗ_apply_eq_lift`: `doubleChainₗ` is the tensor-chain lift
  of the double steps `TauCeti.TensorChain.liftInPairs` of the steps `chainStep`.
* `Representation.CoindKernel.doubleChainₗ_tprod`, `doubleChainₗ_tprod_nat`: on a pure tensor of
  pairs, the composite of the double steps by the pairs.
* `Representation.CoindKernel.doubleChainₗ_tprod_tmul`: on a pure tensor of pure pairs, the chain
  of all `2 * p` steps.

## Provenance

Adapted from `New.doubleLiftChain` in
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
  [∀ j, TopologicalSpace (G j)] [∀ j, SeparatelyContinuousMul (G j)] [∀ j, AddCommMonoid (W j)]
  [∀ j, Module R (W j)] [∀ j, Module ℚ (W (j + 1))] [∀ j, AddCommMonoid (S j)]
  [∀ j, Module R (S j)] {φ : ∀ j, H j →* G j} {σ : ∀ j, Representation R (H j) (W j)}
  (k : ∀ j, CoindKernel (φ j) (φ (j + 1)) (σ j) (σ (j + 1)) (S j)) {K : ∀ j, Subgroup (G j)}
  {p : ℕ} (hK : ∀ j < 2 * p, HasFiniteType (φ j).range (K j))

/-- The **double-lift chain** of length `2 * p`, with data in pairs: `chainₗ` after flattening
`⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))` into `⨂[R] j : Fin (2 * p), S j`. -/
def doubleChainₗ :
    (⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) →ₗ[R]
      (coind (φ 0) (σ 0)).smoothVectors.toSubmodule →ₗ[R]
        (coind (φ (2 * p)) (σ (2 * p))).smoothVectors.toSubmodule :=
  chainₗ k hK ∘ₗ TauCeti.PiTensorProduct.ofPairsMap R S p

/-- `doubleChainₗ` is `chainₗ` after flattening the pairs. -/
theorem doubleChainₗ_apply (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    doubleChainₗ k hK z = chainₗ k hK (TauCeti.PiTensorProduct.ofPairsMap R S p z) :=
  (rfl)

/-- `doubleChainₗ` at `z` and `f` is the tensor-chain lift from `f` of the double steps
`TauCeti.TensorChain.liftInPairs`, each composing two consecutive steps `chainStep`. -/
theorem doubleChainₗ_apply_eq_lift (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1)))
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) :
    doubleChainₗ k hK z f =
      TensorChain.lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1))
        (M := fun i ↦ (coind (φ (2 * i)) (σ (2 * i))).smoothVectors.toSubmodule)
        (TensorChain.liftInPairs (chainStep k hK)) f p z := by
  rw [doubleChainₗ_apply, chainₗ_apply, TensorChain.lift_ofPairsMap_apply]

/-- On the pure tensor of a family of pairs `τ` indexed by `Fin p`, `doubleChainₗ` is the
multilinear composite of the double steps `TauCeti.TensorChain.liftInPairs` by the `τ i`. -/
@[simp]
theorem doubleChainₗ_tprod (τ : ∀ i : Fin p, S (2 * (i : ℕ)) ⊗[R] S (2 * (i : ℕ) + 1)) :
    doubleChainₗ k hK (PiTensorProduct.tprod R τ) =
      MultilinearMap.compUpTo (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1))
        (M := fun i ↦ (coind (φ (2 * i)) (σ (2 * i))).smoothVectors.toSubmodule)
        (TensorChain.liftInPairs (chainStep k hK)) p τ := by
  ext f
  rw [doubleChainₗ_apply_eq_lift, TensorChain.lift_tprod]

/-- On the pure tensor of the first `p` pairs of a sequence `τ`, `doubleChainₗ` is the composite
of the double steps `TauCeti.TensorChain.liftInPairs` by the `τ i` (`New.doubleLiftChain`). -/
theorem doubleChainₗ_tprod_nat (τ : ∀ i, S (2 * i) ⊗[R] S (2 * i + 1)) :
    doubleChainₗ k hK (PiTensorProduct.tprod R fun i : Fin p ↦ τ i) =
      LinearMap.compUpTo
        (M := fun i ↦ (coind (φ (2 * i)) (σ (2 * i))).smoothVectors.toSubmodule)
        (fun i ↦ TensorChain.liftInPairs (chainStep k hK) i (τ i)) p := by
  ext f
  rw [doubleChainₗ_apply_eq_lift, TensorChain.lift_tprod_nat]

/-- On the pure tensor of the pure pairs `Φ (2 * i) ⊗ₜ Φ (2 * i + 1)`, `doubleChainₗ` is the
composite of all `2 * p` steps by the `Φ j`. -/
theorem doubleChainₗ_tprod_tmul (Φ : ∀ j, S j) :
    doubleChainₗ k hK (PiTensorProduct.tprod R fun i : Fin p ↦ Φ (2 * i) ⊗ₜ[R] Φ (2 * i + 1)) =
      LinearMap.compUpTo (fun j ↦ chainStep k hK j (Φ j)) (2 * p) := by
  rw [doubleChainₗ_apply, TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul, chainₗ_tprod_nat]

end Representation.CoindKernel
