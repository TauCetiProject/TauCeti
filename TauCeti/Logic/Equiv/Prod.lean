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
* `Equiv.sumEquivFinTwoProd`: the two summands of `α ⊕ α` are the two copies of `α` in `Fin 2 × α`.

## Regrouping a triple product

* `Equiv.prodAssocRightComm`: the equivalence `α × β × γ ≃ (α × γ) × β` sending `(a, b, c)` to
  `((a, c), b)`.

## The points of a two-coloured involution

* `Function.Involutive.prodBoolEquiv`: if an involution `f` of `α` changes a colouring of `α` by two
  colours, then `α` is the product of the points of colour `true` with `Bool`: `(x, true)` stands
  for `x` and `(x, false)` for `f x`.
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

/-- The two summands of `α ⊕ α` as the two copies of `α` in `Fin 2 × α`: the first summand is the
copy at `0` and the second is the copy at `1`. This is `Equiv.boolProdEquivSum`, reversed, with
`Fin 2` in place of `Bool`. -/
def sumEquivFinTwoProd (α : Type*) : α ⊕ α ≃ Fin 2 × α :=
  (boolProdEquivSum α).symm.trans (finTwoEquiv.symm.prodCongr (Equiv.refl α))

/-- A point of the first summand goes to the copy at `0`. -/
@[simp]
theorem sumEquivFinTwoProd_inl {α : Type*} (x : α) :
    sumEquivFinTwoProd α (.inl x) = (0, x) := (rfl)

/-- A point of the second summand goes to the copy at `1`. -/
@[simp]
theorem sumEquivFinTwoProd_inr {α : Type*} (x : α) :
    sumEquivFinTwoProd α (.inr x) = (1, x) := (rfl)

/-- A point of the copy at `0` comes from the first summand. -/
@[simp]
theorem sumEquivFinTwoProd_symm_zero {α : Type*} (x : α) :
    (sumEquivFinTwoProd α).symm (0, x) = .inl x := (rfl)

/-- A point of the copy at `1` comes from the second summand. -/
@[simp]
theorem sumEquivFinTwoProd_symm_one {α : Type*} (x : α) :
    (sumEquivFinTwoProd α).symm (1, x) = .inr x := (rfl)

/-- Regroup a triple `(a, b, c)` as `((a, c), b)`: swap the last two factors and reassociate. -/
@[expose, simps]
def prodAssocRightComm (α β γ : Type*) : α × β × γ ≃ (α × γ) × β where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, x.2, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Equiv

namespace Function.Involutive

variable {α : Type*} {f : α → α} (hf : Involutive f) {c : α → Bool} (hc : ∀ x, c (f x) ≠ c x)

/-- If an involution `f` of `α` changes a colouring `c` of `α` by two colours, then every point of
`α` is either a point of colour `true` or the image under `f` of a unique such point. This gives a
bijection with the pairs of a point `x` of colour `true` and a Boolean: `(x, true)` goes to `x` and
`(x, false)` to `f x`. -/
def prodBoolEquiv : {x // c x = true} × Bool ≃ α where
  toFun y := cond y.2 y.1 (f y.1)
  invFun x := if h : c x = true then (⟨x, h⟩, true) else (⟨f x, by have := hc x; grind⟩, false)
  left_inv := by
    rintro ⟨⟨x, hx⟩, _ | _⟩
    · have : c (f x) ≠ true := hx ▸ hc x
      simp [this, hf x]
    · simp [hx]
  right_inv x := by
    by_cases h : c x = true
    · simp [h]
    · simp [h, hf x]

/-- The pair `(x, true)` stands for the point `x` of colour `true`. -/
@[simp]
theorem prodBoolEquiv_apply_true (x : {x // c x = true}) :
    hf.prodBoolEquiv hc (x, true) = x := (rfl)

/-- The pair `(x, false)` stands for the image of `x` under the involution. -/
@[simp]
theorem prodBoolEquiv_apply_false (x : {x // c x = true}) :
    hf.prodBoolEquiv hc (x, false) = f x := (rfl)

/-- A point `x` of colour `true` corresponds to the pair `(x, true)`. -/
theorem prodBoolEquiv_symm_apply_of_eq_true {x : α} (h : c x = true) :
    (hf.prodBoolEquiv hc).symm x = (⟨x, h⟩, true) := by
  rw [Equiv.symm_apply_eq, prodBoolEquiv_apply_true]

/-- The image under the involution of a point `x` of colour `true` corresponds to the pair
`(x, false)`. -/
theorem prodBoolEquiv_symm_apply_map_of_eq_true {x : α} (h : c x = true) :
    (hf.prodBoolEquiv hc).symm (f x) = (⟨x, h⟩, false) := by
  rw [Equiv.symm_apply_eq, prodBoolEquiv_apply_false]

/-- The colour of the point given by a pair is the Boolean of the pair. -/
theorem apply_prodBoolEquiv (y : {x // c x = true} × Bool) : c (hf.prodBoolEquiv hc y) = y.2 := by
  obtain ⟨⟨x, hx⟩, _ | _⟩ := y
  · simpa [hx] using hc x
  · simpa using hx

end Function.Involutive
