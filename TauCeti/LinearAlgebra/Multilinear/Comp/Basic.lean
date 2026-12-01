/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Multilinear composition of chains of bilinear maps

Given a chain of bilinear maps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` over a commutative semiring
`R`, composing the first `j` steps yields a multilinear map
`TauCeti.MultilinearMap.compUpTo b j : (Π i : Fin j, S i) →ₘₗ[R] (M 0 →ₗ[R] M j)` sending `f` to
`b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)`.

## Main definitions and results

* `TauCeti.MultilinearMap.compUpTo`: the `j`-step multilinear composite built recursively via
  `MultilinearMap.constOfIsEmpty` and `MultilinearMap.uncurryRight`.
* `TauCeti.MultilinearMap.compUpTo_zero`, `TauCeti.MultilinearMap.compUpTo_succ`: evaluation at
  length `0` and length `j + 1`.
* `TauCeti.MultilinearMap.compUpTo_nat`: agreement with `TauCeti.LinearMap.compUpTo` on the
  restriction of an `ℕ`-indexed sequence.
* `TauCeti.MultilinearMap.compUpTo_comp`: precomposition with a family of linear maps `t i`.
* `TauCeti.MultilinearMap.compUpTo_intertwine`: stagewise equivariance along intertwining maps
  `a j : M j →ₗ[R] M' j` and `t i : S i →ₗ[R] S' i`.

## Provenance

Factored out of the tensor-chain lift adapted from `grh-lean`
(`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/General/LinearAlgebra/TensorChains.lean`, and built directly from Mathlib's
`MultilinearMap.constOfIsEmpty` and `MultilinearMap.uncurryRight`.
-/

public section

namespace TauCeti.MultilinearMap

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
  {M' : ℕ → Type*} [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the multilinear map sending
`f : ∀ i : Fin j, S i` to the composite `b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)`. -/
def compUpTo (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) :
    ∀ j : ℕ, (Π i : Fin j, S i) →ₘₗ[R] (M 0 →ₗ[R] M j)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) (fun i : Fin 0 ↦ S i) LinearMap.id
  | j + 1 =>
    ((((LinearMap.llcomp R (M 0) (M j) (M (j + 1))).comp (b j)).flip).compMultilinearMap
      (compUpTo b j)).uncurryRight

/-- At length `0`, `compUpTo` evaluates to `LinearMap.id`. -/
@[simp]
theorem compUpTo_zero (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ i : Fin 0, S i) :
    compUpTo b 0 f = LinearMap.id := by
  rw [compUpTo, MultilinearMap.constOfIsEmpty_apply, Function.const_apply]

/-- At length `j + 1`, `compUpTo` composes `b j (f (Fin.last j))` with the `j`-step composite on
`f ∘ Fin.castSucc`. -/
@[simp]
theorem compUpTo_succ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (f : ∀ i : Fin (j + 1), S i) :
    compUpTo b (j + 1) f =
      b j (f (Fin.last j)) ∘ₗ compUpTo b j (fun k : Fin j ↦ f k.castSucc) := by
  simp only [compUpTo, MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.llcomp_apply', Fin.init_def]

/-- On the restriction of a sequence `f : ∀ i : ℕ, S i` to `Fin j`, `compUpTo` agrees with
`TauCeti.LinearMap.compUpTo`. -/
@[simp]
theorem compUpTo_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i) (j : ℕ) :
    compUpTo b j (fun i : Fin j ↦ f i) = TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j := by
  induction j with
  | zero => rw [compUpTo_zero, TauCeti.LinearMap.compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, TauCeti.LinearMap.compUpTo_succ, Fin.val_last, Fin.val_castSucc, ← ih]

/-- Precomposing `compUpTo` with a family of linear maps `t i : S i →ₗ[R] S' i`. -/
theorem compUpTo_comp (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) (f : ∀ i : Fin j, S i) :
    compUpTo b j (fun i : Fin j ↦ t i (f i)) = compUpTo (fun i ↦ b i ∘ₗ t i) j f := by
  induction j with
  | zero => simp [compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, Fin.val_last, Fin.val_castSucc, LinearMap.comp_apply, ih]

/-- Stagewise equivariance: if `a (i + 1) ∘ₗ b i (f i) = b' i (t i (f i)) ∘ₗ a i` for every
`i : Fin j`, then `a j ∘ₗ compUpTo b j f = compUpTo b' j (fun i ↦ t i (f i)) ∘ₗ a 0`. -/
theorem compUpTo_intertwine (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (b' : ∀ j : ℕ, S' j →ₗ[R] M' j →ₗ[R] M' (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (a : ∀ j : ℕ, M j →ₗ[R] M' j)
    (j : ℕ) (f : ∀ i : Fin j, S i)
    (h : ∀ i : Fin j, a (i + 1) ∘ₗ b i (f i) = b' i (t i (f i)) ∘ₗ a i) :
    a j ∘ₗ compUpTo b j f = compUpTo b' j (fun i : Fin j ↦ t i (f i)) ∘ₗ a 0 := by
  induction j with
  | zero => simp [compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, Fin.val_last, Fin.val_castSucc]
    have hlast := h (Fin.last j)
    simp only [Fin.val_last] at hlast
    rw [← LinearMap.comp_assoc, hlast, LinearMap.comp_assoc,
      ih (fun k : Fin j ↦ f k.castSucc)
        (fun k ↦ by simpa only [Fin.val_castSucc] using h k.castSucc),
      ← LinearMap.comp_assoc]

end TauCeti.MultilinearMap
