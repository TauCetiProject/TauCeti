/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Bounds of sublevel sets of order-dense order embeddings

Let `f : β ↪o α` be an order embedding into a linear order whose values are order-dense: every
interval `(a, b)` with `a < b` contains some `f y`. Then the upper bounds of `{y | f y ≤ x}` are
exactly the `y` with `x ≤ f y`, and dually. These are the two polar identities that make
`{y | f y ≤ x}` and `{y | x ≤ f y}` the two sides of a Dedekind cut of `β`.

## Main results

* `OrderEmbedding.upperBounds_setOfPred_apply_le`: `upperBounds {y | f y ≤ x} = {y | x ≤ f y}`.
* `OrderEmbedding.lowerBounds_setOfPred_le_apply`: `lowerBounds {y | x ≤ f y} = {y | f y ≤ x}`.
-/

public section

open Set

namespace OrderEmbedding

variable {α β : Type*} [LinearOrder α] [Preorder β]

/-- If the values of `f` are order-dense, the upper bounds of `{y | f y ≤ x}` are exactly the `y`
with `x ≤ f y`. -/
theorem upperBounds_setOfPred_apply_le (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    upperBounds {y | f y ≤ x} = {y | x ≤ f y} := by
  ext y
  simp only [mem_upperBounds, mem_ofPred_eq]
  refine ⟨fun h ↦ le_of_not_gt fun hyx ↦ ?_, fun h z hz ↦ f.le_iff_le.1 (hz.trans h)⟩
  obtain ⟨z, hyz, hzx⟩ := hf _ _ hyx
  exact (f.le_iff_le.2 (h z hzx.le)).not_gt hyz

/-- The dual of `OrderEmbedding.upperBounds_setOfPred_apply_le`: if the values of `f` are
order-dense, the lower bounds of `{y | x ≤ f y}` are exactly the `y` with `f y ≤ x`. -/
theorem lowerBounds_setOfPred_le_apply (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    lowerBounds {y | x ≤ f y} = {y | f y ≤ x} :=
  upperBounds_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨y, hby, hya⟩ := hf b a hab; ⟨y, hya, hby⟩) x

end OrderEmbedding
