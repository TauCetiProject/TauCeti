/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The tensor product of two finite products

For finite families of modules `M a`, `a ∈ α`, and `N b`, `b ∈ β`, the tensor product
`(Π a, M a) ⊗ (Π b, N b)` is the product of the tensor products `M a ⊗ N b` over all pairs
`(a, b)`. This file states this along an arbitrary bijection `k ↦ (l k, r k)` from an index type
`κ` onto `α × β`, so that the factors of the product are literally `M (l k) ⊗ N (r k)`
(`TauCeti.piTensorPi`). It is assembled from Mathlib's one-sided equivalences
`TensorProduct.piLeft` and `TensorProduct.piRight` and a reindexing of the product. The motivating
instance is `κ = Finset (ι ⊕ ι')` with `l` and `r` the parts of a finite set in `ι` and in `ι'`
(`Finset.sumEquiv`), where the factor at a vertex `U` of the cube of `ι ⊕ ι'` is
`M U.toLeft ⊗ N U.toRight`: this identifies the total space of the tensor product of two hypercubes
of chain complexes with the tensor product of their total spaces.

## Main definitions

* `TauCeti.piTensorPi`: the identification
  `(Π a, M a) ⊗ (Π b, N b) ≃ Π k, M (l k) ⊗ N (r k)` sending `x ⊗ y` to `(x (l k) ⊗ y (r k))ₖ`.

## Main results

* `TauCeti.piTensorPi_tmul`: the image of a pure tensor.
* `TauCeti.piTensorPi_symm_single_tmul`: the inverse sends the pure tensor `a ⊗ b`
  placed at `k` to `Pi.single (l k) a ⊗ Pi.single (r k) b`.
-/

public section

open TensorProduct

namespace TauCeti

variable (R : Type*) [CommSemiring R] {α β κ : Type*} [Finite α] [Finite β] [DecidableEq α]
  [DecidableEq β]
  (M : α → Type*) [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
  (N : β → Type*) [∀ b, AddCommMonoid (N b)] [∀ b, Module R (N b)]
  {l : κ → α} {r : κ → β} (h : Function.Bijective fun k ↦ (l k, r k))

/-- **The tensor product of two finite products** is the product of the tensor products of their
factors: along a bijection `k ↦ (l k, r k)` from `κ` onto `α × β`, the identification
`(Π a, M a) ⊗ (Π b, N b) ≃ Π k, M (l k) ⊗ N (r k)` sending `x ⊗ y` to `(x (l k) ⊗ y (r k))ₖ`. -/
noncomputable def piTensorPi :
    ((a : α) → M a) ⊗[R] ((b : β) → N b) ≃ₗ[R] (k : κ) → M (l k) ⊗[R] N (r k) :=
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  piLeft R _ M ≪≫ₗ LinearEquiv.piCongrRight (fun a ↦ piRight R R (M a) N) ≪≫ₗ
    (LinearEquiv.piCurry R fun a b ↦ M a ⊗[R] N b).symm ≪≫ₗ
    (LinearEquiv.piCongrLeft R (fun s : (_ : α) × β ↦ M s.1 ⊗[R] N s.2)
      ((Equiv.ofBijective _ h).trans (Equiv.sigmaEquivProd α β).symm)).symm

@[simp]
theorem piTensorPi_tmul (x : (a : α) → M a) (y : (b : β) → N b) (k : κ) :
    piTensorPi R M N h (x ⊗ₜ y) k = x (l k) ⊗ₜ y (r k) :=
  -- The factor `M (l k) ⊗ N (r k)` of the target is the factor of the reindexed product only after
  -- unfolding `Equiv.ofBijective` and `Equiv.sigmaEquivProd`, so the composite is not type-correct
  -- at reducible transparency and the simp lemmas of its pieces do not apply. Each piece is defined
  -- by its action on pure tensors and on functions, so the formula holds by unfolding them.
  (rfl)

@[simp]
theorem piTensorPi_symm_single_tmul [DecidableEq κ] (k : κ) (a : M (l k)) (b : N (r k)) :
    (piTensorPi R M N h).symm (Pi.single k (a ⊗ₜ b)) = Pi.single (l k) a ⊗ₜ Pi.single (r k) b := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [piTensorPi_tmul]
  by_cases hj : j = k
  · subst hj
    simp
  -- Distinct indices differ in their left or in their right part.
  rcases not_and_or.mp fun hlr : l j = l k ∧ r j = r k ↦ hj (h.1 (Prod.ext hlr.1 hlr.2))
    with hl | hr
  · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hj]
  · simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hj]

end TauCeti
