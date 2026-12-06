/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The tensor product of two finite products

For finite families of modules `M a`, `a ∈ α`, and `N b`, `b ∈ β`, the tensor product
`(Π a, M a) ⊗ (Π b, N b)` is the product of the tensor products `M a ⊗ N b` over all pairs
`(a, b)`. This file states this along an arbitrary bijection `k ↦ (l k, r k)` from an index type
`κ` onto `α × β`, so that the factors of the product are literally `M (l k) ⊗ N (r k)`
(`TensorProduct.piTensorPi`). The motivating instance is `κ = Finset (ι ⊕ ι')` with `l` and `r`
the parts of a finite set in `ι` and in `ι'` (`Finset.sumEquiv`), where the factor at a vertex `U`
of the cube of `ι ⊕ ι'` is `M U.toLeft ⊗ N U.toRight`: this is how the total complex of a tensor
product of two hypercubes of chain complexes is the tensor product of their total complexes.

## Main definitions

* `TensorProduct.piTensorPi`: the identification `(Π a, M a) ⊗ (Π b, N b) ≃ Π k, M (l k) ⊗ N (r k)`
  sending `x ⊗ y` to `(x (l k) ⊗ y (r k))ₖ`.

## Main results

* `TensorProduct.piTensorPi_tmul`: the image of a pure tensor.
* `TensorProduct.piTensorPi_symm_single_tmul`: the inverse sends the pure tensor `a ⊗ b` placed at
  `k` to `Pi.single (l k) a ⊗ Pi.single (r k) b`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable (R : Type*) [CommSemiring R] {α β κ : Type*}
  (M : α → Type*) [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
  (N : β → Type*) [∀ b, AddCommMonoid (N b)] [∀ b, Module R (N b)]

/-- The map `(Π a, M a) ⊗ (Π b, N b) → Π k, M (l k) ⊗ N (r k)` sending `x ⊗ y` to
`(x (l k) ⊗ y (r k))ₖ`. -/
noncomputable def piTensorPiHom (l : κ → α) (r : κ → β) :
    ((a : α) → M a) ⊗[R] ((b : β) → N b) →ₗ[R] (k : κ) → M (l k) ⊗[R] N (r k) :=
  LinearMap.pi fun k ↦ map (LinearMap.proj (l k)) (LinearMap.proj (r k))

@[simp]
theorem piTensorPiHom_tmul (l : κ → α) (r : κ → β) (x : (a : α) → M a) (y : (b : β) → N b)
    (k : κ) : piTensorPiHom R M N l r (x ⊗ₜ y) k = x (l k) ⊗ₜ y (r k) :=
  (rfl)

variable [Fintype κ] [DecidableEq α] [DecidableEq β]

/-- The map `Π k, M (l k) ⊗ N (r k) → (Π a, M a) ⊗ (Π b, N b)` sending `(zₖ)` to the sum over `k`
of the images of `zₖ` under `Pi.single (l k) ⊗ Pi.single (r k)`. -/
noncomputable def piTensorPiInv (l : κ → α) (r : κ → β) :
    ((k : κ) → M (l k) ⊗[R] N (r k)) →ₗ[R] ((a : α) → M a) ⊗[R] ((b : β) → N b) :=
  ∑ k, map (LinearMap.single R M (l k)) (LinearMap.single R N (r k)) ∘ₗ LinearMap.proj k

@[simp]
theorem piTensorPiInv_single_tmul [DecidableEq κ] (l : κ → α) (r : κ → β) (k : κ) (a : M (l k))
    (b : N (r k)) :
    piTensorPiInv R M N l r (Pi.single k (a ⊗ₜ b)) = Pi.single (l k) a ⊗ₜ Pi.single (r k) b := by
  rw [piTensorPiInv, LinearMap.sum_apply,
    Fintype.sum_eq_single k fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

variable [Finite α] [Finite β] {l : κ → α} {r : κ → β} (h : Function.Bijective fun k ↦ (l k, r k))

include h in
theorem piTensorPiInv_comp_piTensorPiHom :
    piTensorPiInv R M N l r ∘ₗ piTensorPiHom R M N l r = LinearMap.id := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine ext' fun x y ↦ ?_
  simp only [LinearMap.comp_apply, piTensorPiInv, LinearMap.sum_apply,
    LinearMap.proj_apply, piTensorPiHom_tmul, map_tmul, LinearMap.coe_single, LinearMap.id_apply]
  -- Reindex the sum over `κ` by the pairs `(a, b)`.
  rw [h.sum_comp fun p : α × β ↦ Pi.single p.1 (x p.1) ⊗ₜ[R] Pi.single p.2 (y p.2),
    Fintype.sum_prod_type]
  simp_rw [← tmul_sum, ← sum_tmul, Finset.univ_sum_single]

omit [Finite α] [Finite β] in
include h in
theorem piTensorPiHom_comp_piTensorPiInv :
    piTensorPiHom R M N l r ∘ₗ piTensorPiInv R M N l r = LinearMap.id := by
  classical
  refine LinearMap.pi_ext' fun k ↦ ext' fun a b ↦ funext fun j ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_single, piTensorPiInv_single_tmul,
    piTensorPiHom_tmul, LinearMap.id_apply]
  by_cases hj : j = k
  · subst hj
    simp
  · -- Distinct indices differ in their left or in their right part.
    have hlr : l j ≠ l k ∨ r j ≠ r k := by
      by_contra! hlr
      exact hj (h.1 (Prod.ext hlr.1 hlr.2))
    rcases hlr with hl | hr
    · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hj]
    · simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hj]

/-- **The tensor product of two finite products** is the product of the tensor products of their
factors: along a bijection `k ↦ (l k, r k)` from `κ` onto `α × β`, the identification
`(Π a, M a) ⊗ (Π b, N b) ≃ Π k, M (l k) ⊗ N (r k)` sending `x ⊗ y` to `(x (l k) ⊗ y (r k))ₖ`. -/
noncomputable def piTensorPi :
    ((a : α) → M a) ⊗[R] ((b : β) → N b) ≃ₗ[R] (k : κ) → M (l k) ⊗[R] N (r k) :=
  LinearEquiv.ofLinearMap (piTensorPiHom R M N l r) (piTensorPiInv R M N l r)
    (piTensorPiHom_comp_piTensorPiInv R M N h) (piTensorPiInv_comp_piTensorPiHom R M N h)

/-- The identification of `TensorProduct.piTensorPi` is the map `x ⊗ y ↦ (x (l k) ⊗ y (r k))ₖ`. -/
theorem piTensorPi_toLinearMap :
    (piTensorPi R M N h).toLinearMap = piTensorPiHom R M N l r :=
  (rfl)

/-- The inverse of the identification of `TensorProduct.piTensorPi`. -/
theorem piTensorPi_symm_toLinearMap :
    (piTensorPi R M N h).symm.toLinearMap = piTensorPiInv R M N l r :=
  (rfl)

@[simp]
theorem piTensorPi_tmul (x : (a : α) → M a) (y : (b : β) → N b) (k : κ) :
    piTensorPi R M N h (x ⊗ₜ y) k = x (l k) ⊗ₜ y (r k) :=
  (rfl)

@[simp]
theorem piTensorPi_symm_single_tmul [DecidableEq κ] (k : κ) (a : M (l k)) (b : N (r k)) :
    (piTensorPi R M N h).symm (Pi.single k (a ⊗ₜ b)) = Pi.single (l k) a ⊗ₜ Pi.single (r k) b :=
  piTensorPiInv_single_tmul R M N l r k a b

end TensorProduct
