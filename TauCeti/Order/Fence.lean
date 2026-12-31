/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Relation
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Preorder.Chain

/-!
# Fences

The *fence*, or zigzag poset, with `n` elements is the partial order on `x₀, …, x_{n-1}` whose only
strict relations are `x₀ < x₁ > x₂ < x₃ > ⋯`: each element is comparable with its neighbours only,
the elements at even positions are minimal and those at odd positions are maximal.

A map out of a fence is strictly monotone exactly when its values go up and down in turn
(`TauCeti.Fence.strictMono_iff`), so the strictly monotone bijections from the fence to `Fin n` are
the permutations `σ` with `σ 0 < σ 1 > σ 2 < ⋯`. Likewise a map is monotone exactly when its values
go weakly up and down in turn (`TauCeti.Fence.monotone_iff`). The comparability graph of a fence is
a path (`TauCeti.Fence.symmGen_le_iff`), so every chain has at most two elements
(`IsChain.card_le_two_of_fence`).

## Main definitions

* `TauCeti.Fence n`: the fence with `n` elements.
* `TauCeti.Fence.equivFin`: the bijection of the fence with `Fin n` giving the positions.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Example 4.3.
-/

public section

namespace TauCeti

/-- The **fence** with `n` elements `x₀, …, x_{n-1}`, also called the zigzag poset, whose only
strict relations are `x₀ < x₁ > x₂ < x₃ > ⋯`. It is a copy of `Fin n` whose order is
different as soon as `3 ≤ n`. -/
@[ext]
structure Fence (n : ℕ) where
  /-- The position of an element of the fence, counted from `0`. -/
  toFin : Fin n
deriving DecidableEq

namespace Fence

variable {n : ℕ}

/-- The bijection of the fence with `Fin n` that sends an element to its position. It is not
monotone when `3 ≤ n`, since `x₂ < x₁`. -/
def equivFin : Fence n ≃ Fin n where
  toFun := toFin
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivFin_apply (x : Fence n) : equivFin x = x.toFin :=
  (rfl)

@[simp]
theorem equivFin_symm_apply (i : Fin n) : equivFin.symm i = ⟨i⟩ :=
  (rfl)

instance : Fintype (Fence n) := .ofEquiv _ equivFin.symm

@[simp]
theorem card_eq (n : ℕ) : Fintype.card (Fence n) = n := by
  simpa using Fintype.card_congr (equivFin (n := n))

instance : PartialOrder (Fence n) :=
  haveI : IsStrictOrder (Fence n) fun x y ↦ Even x.toFin.val ∧
      (x.toFin.val + 1 = y.toFin.val ∨ y.toFin.val + 1 = x.toFin.val) :=
    { irrefl := by grind
      trans := by grind }
  partialOrderOfSO fun x y ↦ Even x.toFin.val ∧
    (x.toFin.val + 1 = y.toFin.val ∨ y.toFin.val + 1 = x.toFin.val)

/-- The order of the fence: distinct elements are related exactly when they are neighbours and the
smaller one has an even position. -/
theorem le_iff {x y : Fence n} : x ≤ y ↔ x = y ∨ Even x.toFin.val ∧
    (x.toFin.val + 1 = y.toFin.val ∨ y.toFin.val + 1 = x.toFin.val) :=
  Iff.rfl

/-- The strict order of the fence: the smaller element has an even position and the larger one is
next to it. -/
theorem lt_iff {x y : Fence n} : x < y ↔ Even x.toFin.val ∧
    (x.toFin.val + 1 = y.toFin.val ∨ y.toFin.val + 1 = x.toFin.val) :=
  Iff.rfl

instance : DecidableLE (Fence n) := fun _ _ ↦ decidable_of_iff _ le_iff.symm

instance : DecidableLT (Fence n) := fun _ _ ↦ decidable_of_iff _ lt_iff.symm

/-- **The comparability graph of a fence is a path**: two elements are comparable exactly when they
are equal or neighbours. -/
theorem symmGen_le_iff {x y : Fence n} : Relation.SymmGen (· ≤ ·) x y ↔
    x = y ∨ x.toFin.val + 1 = y.toFin.val ∨ y.toFin.val + 1 = x.toFin.val := by
  rw [Relation.SymmGen, le_iff, le_iff]
  grind

/-- A chain of a fence has at most two elements. -/
theorem _root_.IsChain.card_le_two_of_fence {s : Finset (Fence n)}
    (hs : IsChain (· ≤ ·) (s : Set (Fence n))) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 h
  have h₁ := symmGen_le_iff.1 (hs hx hy hxy)
  have h₂ := symmGen_le_iff.1 (hs hx hz hxz)
  have h₃ := symmGen_le_iff.1 (hs hy hz hyz)
  grind

/-- A map out of a fence is strictly monotone exactly when its values go up and down in turn:
`f x₀ < f x₁ > f x₂ < ⋯`. -/
theorem strictMono_iff {α : Type*} [Preorder α] {f : Fence n → α} :
    StrictMono f ↔ ∀ i (h : i + 1 < n),
      (Even i → f ⟨⟨i, by omega⟩⟩ < f ⟨⟨i + 1, h⟩⟩) ∧
        (Odd i → f ⟨⟨i + 1, h⟩⟩ < f ⟨⟨i, by omega⟩⟩) := by
  refine ⟨fun hf i h ↦ ⟨fun hi ↦ hf (lt_iff.2 ⟨hi, .inl rfl⟩),
    fun hi ↦ hf (lt_iff.2 ⟨hi.add_one, .inr rfl⟩)⟩, fun hf ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ hab ↦ ?_⟩
  obtain ⟨he, rfl | rfl⟩ := lt_iff.1 hab
  · exact (hf a hb).1 he
  · exact (hf b ha).2 (by simpa [Nat.even_add_one] using he)

/-- A map out of a fence is monotone exactly when its values go weakly up and down in turn:
`f x₀ ≤ f x₁ ≥ f x₂ ≤ ⋯`. -/
theorem monotone_iff {α : Type*} [Preorder α] {f : Fence n → α} :
    Monotone f ↔ ∀ i (h : i + 1 < n),
      (Even i → f ⟨⟨i, by omega⟩⟩ ≤ f ⟨⟨i + 1, h⟩⟩) ∧
        (Odd i → f ⟨⟨i + 1, h⟩⟩ ≤ f ⟨⟨i, by omega⟩⟩) := by
  refine ⟨fun hf i h ↦ ⟨fun hi ↦ hf (le_iff.2 (.inr ⟨hi, .inl rfl⟩)),
    fun hi ↦ hf (le_iff.2 (.inr ⟨hi.add_one, .inr rfl⟩))⟩, fun hf ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ hab ↦ ?_⟩
  obtain h | ⟨he, rfl | rfl⟩ := le_iff.1 hab
  · rw [h]
  · exact (hf a hb).1 he
  · exact (hf b ha).2 (by simpa [Nat.even_add_one] using he)

end Fence

end TauCeti
