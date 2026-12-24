/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Prod

/-!
# Product equivalences

## Coordinates of the inverse of `Equiv.piSplitAt`

`Equiv.piSplitAt i β` splits a dependent function `f : ∀ j, β j` into its value at `i` and its
restriction to the other indices. Its inverse rebuilds a function from a pair `(a, b)`: the
rebuilt function is `a` at `i` and `b k` at every other index `k`. These lemmas are not
`@[simp]`: Mathlib's simp lemma `Equiv.piSplitAt_symm_apply` already rewrites their left-hand
sides.

## Main results

* `Equiv.piSplitAt_symm_apply_self`: the value at `i` of the rebuilt function is `a`.
* `Equiv.piSplitAt_symm_apply_val`: its value at an index `k ≠ i` is `b k`.

## Pairing two copies of an index type

* `Equiv.sumArrowEquivArrowProd`: a family indexed by `ι ⊕ ι` is a family of pairs indexed by `ι`.

## Regrouping a triple product

* `Equiv.prodAssocRightComm`: the equivalence `α × β × γ ≃ (α × γ) × β` sending `(a, b, c)` to
  `((a, c), b)`.
-/

public section

namespace Equiv

variable {α : Type*} [DecidableEq α] (i : α) (β : α → Type*) (a : β i)
  (b : ∀ j : {j // j ≠ i}, β j)

/-- The function rebuilt by the inverse of `Equiv.piSplitAt i β` from `(a, b)` is `a` at `i`. -/
theorem piSplitAt_symm_apply_self : (piSplitAt i β).symm (a, b) i = a := by
  simp

/-- The function rebuilt by the inverse of `Equiv.piSplitAt i β` from `(a, b)` is `b k` at an
index `k ≠ i`. -/
theorem piSplitAt_symm_apply_val (k : {j // j ≠ i}) : (piSplitAt i β).symm (a, b) k = b k := by
  simp [k.property]

end Equiv

namespace Equiv

/-- Pair the values of a function on the two copies of `ι`. -/
def sumArrowEquivArrowProd (ι α : Type*) : (ι ⊕ ι → α) ≃ (ι → α × α) :=
  (sumArrowEquivProdArrow ι ι α).trans (arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ α)).symm

/-- The pair at `i` records the values at `inl i` and `inr i`, in that order. -/
@[simp]
theorem sumArrowEquivArrowProd_apply {ι α : Type*} (y : ι ⊕ ι → α) (i : ι) :
    sumArrowEquivArrowProd ι α y i = (y (.inl i), y (.inr i)) := (rfl)

/-- The inverse recovers the first coordinate on the left summand. -/
@[simp]
theorem sumArrowEquivArrowProd_symm_apply_inl {ι α : Type*} (x : ι → α × α) (i : ι) :
    (sumArrowEquivArrowProd ι α).symm x (.inl i) = (x i).1 := (rfl)

/-- The inverse recovers the second coordinate on the right summand. -/
@[simp]
theorem sumArrowEquivArrowProd_symm_apply_inr {ι α : Type*} (x : ι → α × α) (i : ι) :
    (sumArrowEquivArrowProd ι α).symm x (.inr i) = (x i).2 := (rfl)

/-- Regroup a triple `(a, b, c)` as `((a, c), b)`: swap the last two factors and reassociate. -/
@[expose, simps]
def prodAssocRightComm (α β γ : Type*) : α × β × γ ≃ (α × γ) × β where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, x.2, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Equiv
