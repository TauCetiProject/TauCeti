/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover

/-!
# Counting covers in a product order

A cover in the componentwise order on `α × β` is a cover in one coordinate and an equality in the
other (`Prod.covBy_iff`). This file counts the covers of a pair, and the common covers of two pairs,
in terms of the two factors. The counts are values of `Set.encard`, so no finiteness is needed.

## Main results

* `Prod.upperCovers_eq_union`, `Prod.lowerCovers_eq_union`: the covers of a pair.
* `Prod.encard_upperCovers`, `Prod.encard_lowerCovers`: the number of covers of a pair is the sum
  of the numbers of covers of its coordinates.
* `TauCeti.Prod.encard_commonUpperCovers_eq_encard_commonLowerCovers`: if in both factors any two
  distinct elements have as many common upper covers as common lower covers, the same holds in the
  product.
  For two pairs that differ in both coordinates this needs no hypothesis on the factors
  (`TauCeti.Prod.encard_commonUpperCovers_eq_encard_commonLowerCovers_of_ne`).
-/

public section

open Set

namespace Prod

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The upper covers of a pair raise one coordinate to an upper cover and keep the other. -/
@[to_dual
/-- The lower covers of a pair lower one coordinate to a lower cover and keep the other. -/]
theorem upperCovers_eq_union (x : α × β) :
    {y | x ⋖ y} = (·, x.2) '' {a | x.1 ⋖ a} ∪ (x.1, ·) '' {b | x.2 ⋖ b} := by
  ext ⟨a, b⟩
  simp [covBy_iff]

/-- A pair has as many upper covers as its two coordinates together. -/
@[to_dual /-- A pair has as many lower covers as its two coordinates together. -/]
theorem encard_upperCovers (x : α × β) :
    {y | x ⋖ y}.encard = {a | x.1 ⋖ a}.encard + {b | x.2 ⋖ b}.encard := by
  rw [upperCovers_eq_union, encard_union_eq, (mk_left_injective _).encard_image,
    (mk_right_injective _).encard_image]
  exact disjoint_image_image fun _ ha _ _ e ↦ ha.ne' (congrArg Prod.fst e)

end Prod

namespace TauCeti.Prod

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The common upper covers of two pairs with the same first coordinate and distinct second
coordinates keep the first coordinate and raise the second to a common upper cover. -/
@[to_dual
/-- The common lower covers of two pairs with the same first coordinate and distinct second
coordinates keep the first coordinate and lower the second to a common lower cover. -/]
theorem commonUpperCovers_mk_right (a : α) {b d : β} (h : b ≠ d) :
    {u | (a, b) ⋖ u ∧ (a, d) ⋖ u} = (a, ·) '' {v | b ⋖ v ∧ d ⋖ v} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, Prod.mk_covBy_mk_iff, mem_image, Prod.mk.injEq]
  grind [CovBy.ne]

/-- The common upper covers of two pairs with distinct first coordinates and the same second
coordinate raise the first coordinate to a common upper cover and keep the second. -/
@[to_dual
/-- The common lower covers of two pairs with distinct first coordinates and the same second
coordinate lower the first coordinate to a common lower cover and keep the second. -/]
theorem commonUpperCovers_mk_left {a c : α} (h : a ≠ c) (b : β) :
    {u | (a, b) ⋖ u ∧ (c, b) ⋖ u} = (·, b) '' {v | a ⋖ v ∧ c ⋖ v} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, Prod.mk_covBy_mk_iff, mem_image, Prod.mk.injEq]
  grind [CovBy.ne]

/-- The only candidates for a common upper cover of two pairs that differ in both coordinates are
the two pairs that take one coordinate from each. -/
@[to_dual
/-- The only candidates for a common lower cover of two pairs that differ in both coordinates are
the two pairs that take one coordinate from each. -/]
private theorem commonUpperCovers_mk_of_ne {a c : α} {b d : β} (h₁ : a ≠ c) (h₂ : b ≠ d) :
    {u | (a, b) ⋖ u ∧ (c, d) ⋖ u} =
      {u | u = (a, d) ∧ c ⋖ a ∧ b ⋖ d ∨ u = (c, b) ∧ a ⋖ c ∧ d ⋖ b} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  grind

/-- Two pairs that differ in both coordinates have as many common upper covers as common lower
covers. Such a cover takes one coordinate from each pair, and the pair `(x.1, y.2)` is a common
upper cover exactly when `(y.1, x.2)` is a common lower cover. -/
theorem encard_commonUpperCovers_eq_encard_commonLowerCovers_of_ne {x y : α × β}
    (h₁ : x.1 ≠ y.1) (h₂ : x.2 ≠ y.2) :
    {u | x ⋖ u ∧ y ⋖ u}.encard = {u | u ⋖ x ∧ u ⋖ y}.encard := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rw [commonUpperCovers_mk_of_ne h₁ h₂, commonLowerCovers_mk_of_ne h₁ h₂]
  by_cases hP : c ⋖ a ∧ b ⋖ d
  · have hQ : ¬(a ⋖ c ∧ d ⋖ b) := fun h ↦ hP.1.lt.asymm h.1.lt
    simp [hP, hQ]
  · by_cases hQ : a ⋖ c ∧ d ⋖ b <;> simp [hP, hQ]

/-- If in both factors any two distinct elements have as many common upper covers as common lower
covers, then so do any two distinct pairs. -/
theorem encard_commonUpperCovers_eq_encard_commonLowerCovers
    (hα : ∀ a c : α, a ≠ c → {u | a ⋖ u ∧ c ⋖ u}.encard = {u | u ⋖ a ∧ u ⋖ c}.encard)
    (hβ : ∀ b d : β, b ≠ d → {u | b ⋖ u ∧ d ⋖ u}.encard = {u | u ⋖ b ∧ u ⋖ d}.encard)
    {x y : α × β} (h : x ≠ y) :
    {u | x ⋖ u ∧ y ⋖ u}.encard = {u | u ⋖ x ∧ u ⋖ y}.encard := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain rfl | hac := eq_or_ne a c
  · have hbd : b ≠ d := fun hbd ↦ h (congrArg _ hbd)
    rw [commonUpperCovers_mk_right a hbd, commonLowerCovers_mk_right a hbd,
      (Prod.mk_right_injective a).encard_image, (Prod.mk_right_injective a).encard_image,
      hβ b d hbd]
  obtain rfl | hbd := eq_or_ne b d
  · rw [commonUpperCovers_mk_left hac, commonLowerCovers_mk_left hac,
      (Prod.mk_left_injective b).encard_image, (Prod.mk_left_injective b).encard_image, hα a c hac]
  exact encard_commonUpperCovers_eq_encard_commonLowerCovers_of_ne hac hbd

end TauCeti.Prod
