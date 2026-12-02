/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Composing adjacent bilinear steps on a tensor product

Given bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` over a commutative semiring `R`,
`TauCeti.TensorChain.liftInPairs b i` composes the two adjacent steps `b (2 * i)` and
`b (2 * i + 1)` into a single linear map on `S (2 * i) ⊗[R] S (2 * i + 1)`, sending `s ⊗ₜ s'` to
`b (2 * i + 1) s' ∘ₗ b (2 * i) s`.

## Main definitions

* `TauCeti.TensorChain.liftInPairs`: composing two adjacent bilinear steps into a single linear map
  on the tensor product of their data.

## Main results

* `TauCeti.TensorChain.liftInPairs_tmul`, `TauCeti.TensorChain.liftInPairs_comp_map`: evaluation
  on pure pairs and precomposition with `TensorProduct.map`.
* `TauCeti.TensorChain.linearMapCompUpTo_liftInPairs_tmul`: composing the double steps on pure
  pairs `f (2 * i) ⊗ₜ f (2 * i + 1)` with `LinearMap.compUpTo` agrees with composing the `2 * p`
  single steps `b j (f j)`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), generalized to modules over an arbitrary commutative semiring `R`.
-/

public section

open scoped TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- Composing two adjacent steps `b (2 * i)` and `b (2 * i + 1)` into a single linear map from
`S (2 * i) ⊗[R] S (2 * i + 1)` to `M (2 * i) →ₗ[R] M (2 * (i + 1))` sending `s ⊗ₜ s'` to
`b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
def liftInPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ) :
    S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  -- `2 * (i + 1)` is definitionally `(2 * i + 1) + 1`.
  TensorProduct.lift
    ((LinearMap.llcomp R (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂
      (b (2 * i + 1)) (b (2 * i))).flip

/-- The double step with pure datum `s ⊗ₜ s'` is the composite `b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
@[simp]
theorem liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ)
    (s : S (2 * i)) (s' : S (2 * i + 1)) :
    liftInPairs b i (s ⊗ₜ[R] s') =
      -- `2 * (i + 1)` is definitionally `(2 * i + 1) + 1`.
      b (2 * i + 1) s' ∘ₗ b (2 * i) s := by
  ext y
  simp [liftInPairs]

/-- Precomposing `liftInPairs b i` with `TensorProduct.map (t (2 * i)) (t (2 * i + 1))` replaces
each bilinear step `b j` by `b j ∘ₗ t j`. -/
theorem liftInPairs_comp_map (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (i : ℕ) :
    liftInPairs b i ∘ₗ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) =
      liftInPairs (fun j ↦ b j ∘ₗ t j) i :=
  TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Composing the double steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` with
`LinearMap.compUpTo` gives the same value at `x` as composing the single steps `b j (f j)` for
`j < 2 * p`. -/
theorem linearMapCompUpTo_liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ j : ℕ, S j) (p : ℕ) (x : M 0) :
    LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (f (2 * i) ⊗ₜ[R] f (2 * i + 1))) p x =
      LinearMap.compUpTo (fun j ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    exact (LinearMap.compUpTo_zero_apply (M := fun i ↦ M (2 * i)) _ x).trans
      (LinearMap.compUpTo_zero_apply (fun j ↦ b j (f j)) x).symm
  | succ p ih =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    rw [LinearMap.compUpTo_succ_apply, ih, liftInPairs_tmul, LinearMap.comp_apply]
    exact (congrArg (b (2 * p + 1) (f (2 * p + 1)))
      (LinearMap.compUpTo_succ_apply (fun j ↦ b j (f j)) (2 * p) x).symm).trans
      (LinearMap.compUpTo_succ_apply (fun j ↦ b j (f j)) (2 * p + 1) x).symm

end TauCeti.TensorChain
