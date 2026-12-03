/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Comp.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Linear lifts on finite tensor chains

Given a family of `R`-modules `S : ℕ → Type*` over a commutative semiring `R`, the `j`-fold tensor
chain is Mathlib's `⨂[R] i : Fin j, S i` (`PiTensorProduct R fun i : Fin j ↦ S i`). A chain of
bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` induces the multilinear composite
`TauCeti.MultilinearMap.compUpTo b j`, which descends via `PiTensorProduct.lift` to
`TauCeti.TensorChain.liftₗ b j : M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j` (unbundled as
`TauCeti.TensorChain.lift b x j`).

## Main definitions and results

* `TauCeti.TensorChain.liftₗ`, `TauCeti.TensorChain.lift`: the linear extension of
  `TauCeti.MultilinearMap.compUpTo` to `⨂[R] i : Fin j, S i` (linear in the starting vector
  `x : M 0`), with `lift_tprod`, `lift_tprod_nat`, `lift_zero_apply`, `lift_finSnoc`,
  `lift_finSnoc_id`, `lift_comp_map`, `map_eq_lift_finSnoc`, and stagewise equivariance
  `lift_intertwine`.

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
`LinearMap.compUpTo (fun i ↦ b i (f i)) j x`. -/
theorem lift_tprod_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i) (x : M 0)
    (j : ℕ) :
    lift b x j (PiTensorProduct.tprod R (fun i : Fin j ↦ f i)) =
      LinearMap.compUpTo (fun i ↦ b i (f i)) j x := by
  rw [lift_tprod, TauCeti.MultilinearMap.compUpTo_nat]

/-- On the empty tensor product `⨂[R] i : Fin 0, S i` (length zero), `lift b x 0` scales `x` by
`PiTensorProduct.isEmptyEquiv (Fin 0) z`. -/
@[simp]
theorem lift_zero_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0)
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

/-- Evaluating `lift b x (j + 1)` on `PiTensorProduct.finSnoc R _ s z` applies `b j s` to
`lift b x j z`. -/
@[simp]
theorem lift_finSnoc (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) (s : S j)
    (z : ⨂[R] i : Fin j, S i) :
    lift b x (j + 1) (PiTensorProduct.finSnoc R (fun i : Fin (j + 1) ↦ S i) s z) =
      b j s (lift b x j z) := by
  have h : lift b x (j + 1) ∘ₗ PiTensorProduct.finSnoc R (fun i : Fin (j + 1) ↦ S i) s =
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
        (fun i ↦ PiTensorProduct.finSnoc R (fun k : Fin (i + 1) ↦ S k))
        (PiTensorProduct.tprod R isEmptyElim) j = LinearMap.id := by
  induction j with
  | zero =>
    apply PiTensorProduct.ext; ext f
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    simp
  | succ j ih =>
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.id_apply]
    rw [← Fin.snoc_init_self f, ← PiTensorProduct.finSnoc_tprod, lift_finSnoc, ih,
      LinearMap.id_apply, PiTensorProduct.finSnoc_tprod]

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
        (fun i ↦ PiTensorProduct.finSnoc R (fun k : Fin (i + 1) ↦ S' k) ∘ₗ t i)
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

end CommSemiring

end TauCeti.TensorChain
