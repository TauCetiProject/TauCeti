/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Pairs

/-!
# Tensor-chain lifts and pair flattening

`TauCeti.PiTensorProduct.ofPairsMap` flattens adjacent-pair tensor data from
`⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))` into `⨂[R] k : Fin (2 * p), S k`, and
`TauCeti.TensorChain.liftInPairs` composes two adjacent bilinear steps `b (2 * i)` and
`b (2 * i + 1)` into a single bilinear step on `S (2 * i) ⊗[R] S (2 * i + 1)`. This file shows
that evaluating the tensor-chain lift `TauCeti.TensorChain.lift b x (2 * p)` after flattening an
arbitrary grouped tensor agrees with the lift `lift (liftInPairs b) x p` of the double steps.

## Main results

* `TauCeti.TensorChain.lift_finSnocPair`: applying `lift b x` to `finSnocPair` matches
  `TauCeti.TensorChain.liftInPairs`.
* `TauCeti.TensorChain.lift_comp_ofPairsMap`, `TauCeti.TensorChain.lift_ofPairsMap_apply`:
  evaluating `lift b x (2 * p)` after flattening an arbitrary grouped tensor agrees with lifting
  the double steps `liftInPairs b`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` and generalized to modules over an arbitrary
commutative semiring `R`.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- Applying `lift b x` to a double append `finSnocPair R S p τ r` equals applying the double step
`liftInPairs b p τ` to `lift b x (2 * p) r`. -/
@[simp]
theorem lift_finSnocPair (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ)
    (τ : S (2 * p) ⊗[R] S (2 * p + 1)) (r : ⨂[R] k : Fin (2 * p), S k) :
    lift b x (2 * (p + 1)) (TauCeti.PiTensorProduct.finSnocPair R S p τ r) =
      liftInPairs b p τ (lift b x (2 * p) r) := by
  induction τ with
  | tmul s s' =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    simp only [TauCeti.PiTensorProduct.finSnocPair_tmul, liftInPairs_tmul, LinearMap.comp_apply]
    exact (lift_finSnoc b x (2 * p + 1) s'
        (PiTensorProduct.finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s r)).trans
      (congrArg (b (2 * p + 1) s') (lift_finSnoc b x (2 * p) s r))
  | add τ₁ τ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Evaluating `lift b x (2 * p)` after flattening along `ofPairsMap R S p` equals lifting the
double steps `liftInPairs b` directly on `⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))`. -/
theorem lift_comp_ofPairsMap (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ) :
    lift b x (2 * p) ∘ₗ TauCeti.PiTensorProduct.ofPairsMap R S p =
      lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1)) (M := fun i ↦ M (2 * i))
        (liftInPairs b) x p := by
  induction p with
  | zero =>
    apply PiTensorProduct.ext; ext τ
    -- `2 * 0` is definitionally `0`.
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      TauCeti.PiTensorProduct.ofPairsMap_zero_tprod, lift_tprod,
      TauCeti.MultilinearMap.compUpTo_zero, LinearMap.id_apply]
    exact LinearMap.congr_fun (TauCeti.MultilinearMap.compUpTo_zero b _) x
  | succ p ih =>
    apply PiTensorProduct.ext; ext τ
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      TauCeti.PiTensorProduct.ofPairsMap_succ_tprod, lift_finSnocPair, lift_tprod,
      TauCeti.MultilinearMap.compUpTo_succ, Fin.init_def]
    have hprev := LinearMap.congr_fun ih (PiTensorProduct.tprod R fun i : Fin p ↦ τ i.castSucc)
    simp only [LinearMap.comp_apply, lift_tprod] at hprev
    rw [hprev]

/-- Pointwise form of `lift_comp_ofPairsMap`: evaluating `lift b x (2 * p)` on `ofPairsMap R S p z`
equals lifting the double steps `liftInPairs b` on `z`. -/
@[simp]
theorem lift_ofPairsMap_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ)
    (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    lift b x (2 * p) (TauCeti.PiTensorProduct.ofPairsMap R S p z) =
      lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1)) (M := fun i ↦ M (2 * i))
        (liftInPairs b) x p z :=
  LinearMap.congr_fun (lift_comp_ofPairsMap b x p) z

end TauCeti.TensorChain
