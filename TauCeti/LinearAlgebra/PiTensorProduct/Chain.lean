/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Comp.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Linear lifts and pair-step composition on finite tensor chains

Given a family of `R`-modules `S : ℕ → Type*` over a commutative semiring `R`, the `j`-fold tensor
chain is Mathlib's `⨂[R] i : Fin j, S i` (`PiTensorProduct R fun i : Fin j ↦ S i`). A chain of
bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` induces the multilinear composite
`TauCeti.MultilinearMap.compUpTo b j`, which descends via `PiTensorProduct.lift` to
`TauCeti.TensorChain.liftₗ b j : M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j` (unbundled as
`TauCeti.TensorChain.lift b x j`).

`TauCeti.TensorChain.liftInPairs` composes two adjacent steps `b (2 * i)` and `b (2 * i + 1)` into
a single bilinear step on `S (2 * i) ⊗[R] S (2 * i + 1)`. Meanwhile,
`TauCeti.PiTensorProduct.ofPairsMap` (and `TauCeti.PiTensorProduct.ofPairs`) flattens adjacent-pair
tensor data from `⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))` into `⨂[R] k : Fin (2 * p), S k`.
The bridge theorems `TauCeti.TensorChain.lift_comp_ofPairsMap` and
`TauCeti.TensorChain.lift_ofPairsMap_apply` show that evaluating `lift b x (2 * p)` after
flattening an arbitrary grouped tensor `z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))`
agrees with the tensor-linear lift `lift (liftInPairs b) x p` of the double steps; on a pure tensor
of pair data `TauCeti.PiTensorProduct.ofPairs R τ p`, `TauCeti.TensorChain.lift_ofPairs`
specializes this to the ordinary composite of the evaluated double steps `liftInPairs b i (τ i)`.

## Main definitions and results

* `TauCeti.TensorChain.liftₗ`, `TauCeti.TensorChain.lift`: the linear extension of
  `TauCeti.MultilinearMap.compUpTo` to `⨂[R] i : Fin j, S i` (linear in the starting vector
  `x : M 0`), with `lift_tprod`, `lift_tprod_nat`, `lift_length_zero_apply`, `lift_zero`,
  `lift_add`, `lift_smul`, `lift_sub`, `lift_finSnoc`, `lift_finSnoc_id`, `lift_comp_map`,
  `map_eq_lift_finSnoc`, and stagewise equivariance `lift_intertwine`.
* `TauCeti.TensorChain.liftInPairs`, `TauCeti.TensorChain.liftInPairs_tmul`,
  `TauCeti.TensorChain.liftInPairs_comp_map`: composing adjacent steps `b (2 * i)` and
  `b (2 * i + 1)` into a double step on `S (2 * i) ⊗[R] S (2 * i + 1)`.
* `TauCeti.TensorChain.lift_comp_ofPairsMap`, `TauCeti.TensorChain.lift_ofPairsMap_apply`:
  evaluating `lift b x (2 * p)` after flattening an arbitrary grouped tensor agrees with lifting
  the double steps `liftInPairs b`.
* `TauCeti.TensorChain.lift_ofPairs`, `TauCeti.TensorChain.compUpTo_liftInPairs_tmul`: on pure
  tensors of pair data `ofPairs R τ p`, this specializes to composing the evaluated double steps
  `liftInPairs b i (τ i)`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` (`⨂[R] i : Fin j, S i`) and generalized from
`ℂ`-vector spaces and `ModuleCat ℂ` to modules over an arbitrary commutative semiring `R` in any
universes.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.TensorChain

section CommSemiring

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
  {M' : ℕ → Type*} [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]

/-! ### Universal lift on `⨂[R] i : Fin j, S i` -/

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the linear map
`M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j` sending a starting vector `x : M 0` and pure tensor
`⨂ₜ[R] i, f i` to `TauCeti.MultilinearMap.compUpTo b j f x`. -/
def liftₗ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ) :
    M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j :=
  (PiTensorProduct.lift (TauCeti.MultilinearMap.compUpTo b j)).flip

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` and `x : M 0`, the linear map from
`⨂[R] i : Fin j, S i` to `M j` extending `f ↦ TauCeti.MultilinearMap.compUpTo b j f x`. -/
def lift (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) :
    (⨂[R] i : Fin j, S i) →ₗ[R] M j :=
  liftₗ b j x

/-- Applying the bundled `liftₗ b j` to `x : M 0` gives `lift b x j`. -/
@[simp]
theorem liftₗ_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ) (x : M 0) :
    liftₗ b j x = lift b x j := by
  rw [lift]

/-- On a pure tensor `PiTensorProduct.tprod R f`, `lift b x j` evaluates
`TauCeti.MultilinearMap.compUpTo`. -/
@[simp]
theorem lift_tprod (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ)
    (f : ∀ i : Fin j, S i) :
    lift b x j (PiTensorProduct.tprod R f) = TauCeti.MultilinearMap.compUpTo b j f x := by
  simp only [lift, liftₗ, LinearMap.flip_apply, PiTensorProduct.lift.tprod]

/-- On the pure tensor of a sequence `f : ∀ i : ℕ, S i`, `lift b x j` evaluates
`TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j x`. -/
theorem lift_tprod_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i) (x : M 0)
    (j : ℕ) :
    lift b x j (PiTensorProduct.tprod R (fun i : Fin j ↦ f i)) =
      TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j x := by
  rw [lift_tprod, TauCeti.MultilinearMap.compUpTo_nat]

/-- On the empty tensor product `⨂[R] i : Fin 0, S i` (length zero), `lift b x 0` scales `x` by
`PiTensorProduct.isEmptyEquiv (Fin 0) z`. -/
@[simp]
theorem lift_length_zero_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0)
    (z : ⨂[R] i : Fin 0, S i) :
    lift b x 0 z = PiTensorProduct.isEmptyEquiv (Fin 0) z • x := by
  have h : lift b x 0 =
      (LinearMap.toSpanSingleton R (M 0) x).comp
        (PiTensorProduct.isEmptyEquiv (Fin 0) : (⨂[R] i : Fin 0, S i) ≃ₗ[R] R).toLinearMap := by
    apply PiTensorProduct.ext
    ext f
    simp
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun h z

/-- `lift` vanishes when the starting vector is `0`. -/
@[simp]
theorem lift_zero (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (0 : M 0) j z = 0 := by
  rw [← liftₗ_apply, map_zero, LinearMap.zero_apply]

/-- `lift` is additive in the starting vector `x`. -/
@[simp]
theorem lift_add (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x y : M 0) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (x + y) j z = lift b x j z + lift b y j z := by
  rw [← liftₗ_apply, map_add, LinearMap.add_apply, liftₗ_apply, liftₗ_apply]

/-- `lift` is `R`-homogeneous in the starting vector `x`. -/
@[simp]
theorem lift_smul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (c : R) (x : M 0) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (c • x) j z = c • lift b x j z := by
  rw [← liftₗ_apply, map_smul, LinearMap.smul_apply, liftₗ_apply]

/-- Evaluating `lift b x (j + 1)` on `TauCeti.PiTensorProduct.finSnoc R _ s z` applies `b j s` to
`lift b x j z`. -/
@[simp]
theorem lift_finSnoc (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) (s : S j)
    (z : ⨂[R] i : Fin j, S i) :
    lift b x (j + 1) (TauCeti.PiTensorProduct.finSnoc R (fun i : Fin (j + 1) ↦ S i) s z) =
      b j s (lift b x j z) := by
  have h : lift b x (j + 1) ∘ₗ TauCeti.PiTensorProduct.finSnoc R (fun i : Fin (j + 1) ↦ S i) s =
      b j s ∘ₗ lift b x j := by
    apply PiTensorProduct.ext
    ext f
    simp
  exact LinearMap.congr_fun h z

/-- Lifting the `finSnoc` chain from the empty tensor `PiTensorProduct.tprod R isEmptyElim`
gives the identity map on `⨂[R] i : Fin j, S i`. -/
@[simp]
theorem lift_finSnoc_id (j : ℕ) :
    lift (R := R) (S := S) (M := fun k ↦ ⨂[R] i : Fin k, S i)
        (fun i ↦ TauCeti.PiTensorProduct.finSnoc R (fun k : Fin (i + 1) ↦ S k))
        (PiTensorProduct.tprod R isEmptyElim) j = LinearMap.id := by
  induction j with
  | zero =>
    apply PiTensorProduct.ext; ext f
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    simp
  | succ j ih =>
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.id_apply]
    rw [← Fin.snoc_init_self f, ← TauCeti.PiTensorProduct.finSnoc_tprod, lift_finSnoc, ih,
      LinearMap.id_apply, TauCeti.PiTensorProduct.finSnoc_tprod]

/-- Precomposing `lift b x j` with `PiTensorProduct.map (fun i : Fin j ↦ t i)` replaces each
bilinear step `b i` by `b i ∘ₗ t i`. -/
theorem lift_comp_map (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (x : M 0) (j : ℕ) :
    lift b x j ∘ₗ PiTensorProduct.map (fun i : Fin j ↦ t i) =
      lift (fun i ↦ b i ∘ₗ t i) x j := by
  apply PiTensorProduct.ext
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    lift_tprod, TauCeti.MultilinearMap.compUpTo_comp]

/-- `PiTensorProduct.map (fun i : Fin j ↦ t i)` is the lift of the precomposed `finSnoc` chain
from the empty tensor. -/
theorem map_eq_lift_finSnoc (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) :
    PiTensorProduct.map (fun i : Fin j ↦ t i) =
      lift (M := fun k ↦ ⨂[R] i : Fin k, S' i)
        (fun i ↦ TauCeti.PiTensorProduct.finSnoc R (fun k : Fin (i + 1) ↦ S' k) ∘ₗ t i)
        (PiTensorProduct.tprod R isEmptyElim) j := by
  rw [← lift_comp_map, lift_finSnoc_id (S := S') j, LinearMap.id_comp]

/-- Stagewise equivariance of `lift`: if stage maps `a j : M j →ₗ[R] M' j` and factor maps
`t i : S i →ₗ[R] S' i` intertwine the bilinear steps on the first `j` stages
(`a (i + 1) ∘ₗ b i s = b' i (t i s) ∘ₗ a i` for `i : Fin j`), then
`a j (lift b x j z) = lift b' (a 0 x) j (PiTensorProduct.map (fun i : Fin j ↦ t i) z)`. -/
theorem lift_intertwine (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (b' : ∀ j : ℕ, S' j →ₗ[R] M' j →ₗ[R] M' (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (a : ∀ j : ℕ, M j →ₗ[R] M' j)
    (x : M 0) (j : ℕ)
    (h : ∀ (i : Fin j) (s : S i), a (i + 1) ∘ₗ b i s = b' i (t i s) ∘ₗ a i)
    (z : ⨂[R] i : Fin j, S i) :
    a j (lift b x j z) =
      lift b' (a 0 x) j (PiTensorProduct.map (fun i : Fin j ↦ t i) z) := by
  have heq : a j ∘ₗ lift b x j =
      lift b' (a 0 x) j ∘ₗ PiTensorProduct.map (fun i : Fin j ↦ t i) := by
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, lift_tprod]
    exact LinearMap.congr_fun
      (TauCeti.MultilinearMap.compUpTo_intertwine b b' t a j f fun i ↦ h i (f i)) x
  exact LinearMap.congr_fun heq z

/-! ### Pair-step composition and bridge to pair flattening -/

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
        (TauCeti.PiTensorProduct.finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s r)).trans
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

/-- The chain of `2 * p` steps evaluated on flattened pair data `ofPairs R τ p` equals the
composite of the `p` double steps `liftInPairs b i (τ i)`. -/
@[simp]
theorem lift_ofPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (TauCeti.PiTensorProduct.ofPairs R τ p) =
      TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (τ i)) p x := by
  rw [TauCeti.PiTensorProduct.ofPairs_eq_ofPairsMap, lift_ofPairsMap_apply, lift_tprod_nat]

/-- Composing the double steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives
the same value at `x` as composing the single steps `b j (f j)` for `j < 2 * p`. -/
theorem compUpTo_liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ j : ℕ, S j) (p : ℕ) (x : M 0) :
    TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (f (2 * i) ⊗ₜ[R] f (2 * i + 1))) p x =
      TauCeti.LinearMap.compUpTo (fun j ↦ b j (f j)) (2 * p) x := by
  simpa only [TauCeti.PiTensorProduct.ofPairs_tmul, lift_tprod_nat] using
    (lift_ofPairs b (fun i ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) p x).symm

end CommSemiring

section AddCommGroup

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]

/-- `lift` preserves subtraction in the starting vector `x`. -/
@[simp]
theorem lift_sub (b : ∀ k : ℕ, S k →ₗ[R] M k →ₗ[R] M (k + 1)) (j : ℕ)
    (x y : M 0) (z : ⨂[R] i : Fin j, S i) :
    lift b (x - y) j z = lift b x j z - lift b y j z := by
  rw [← liftₗ_apply, map_sub, LinearMap.sub_apply, liftₗ_apply, liftₗ_apply]

end AddCommGroup

end TauCeti.TensorChain
